module

public import Gerstenhaber.CanonicalSyzygy.KoszulThree
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The actual length-three Koszul resolution of a quotient by a regular triple.
The resolution and the derived-tensor comparison use the given ring and its
actual ideal. `TorFirst` is explicitly mathlib's `Tor'`, derived in the first
variable; no balance isomorphism with `Tor` is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Gerstenhaber.LocalTorCounterexample

open CategoryTheory CategoryTheory.Limits
open Gerstenhaber.CanonicalSyzygy Gerstenhaber.DP2.LinearRow
open RingTheory.Sequence
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

abbrev mulOperator (M : Type u) [AddCommGroup M] [Module R M] (a : R) :
    Module.End R M := LinearMap.lsmul R M a

theorem mulOperator_commute (M : Type u) [AddCommGroup M] [Module R M]
    (a b : R) : Commute (mulOperator M a) (mulOperator M b) := by
  show mulOperator M a * mulOperator M b = mulOperator M b * mulOperator M a
  ext v
  simp only [mul_apply_eq_comp, LinearMap.lsmul_apply, smul_smul, mul_comm]

theorem mulOperator_range (M : Type u) [AddCommGroup M] [Module R M] (a : R) :
    LinearMap.range (mulOperator M a) = a • (⊤ : Submodule R M) := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
  simp

abbrev oneQuotient (M : Type u) [AddCommGroup M] [Module R M] (a : R) :=
  QuotSMulTop a M

def oneProjection (M : Type u) [AddCommGroup M] [Module R M] (a : R) :
    M →ₗ[R] oneQuotient M a := (a • (⊤ : Submodule R M)).mkQ

theorem oneProjection_exact (M : Type u) [AddCommGroup M] [Module R M] (a : R) :
    LinearMap.range (mulOperator M a) = LinearMap.ker (oneProjection M a) := by
  rw [mulOperator_range, oneProjection, Submodule.ker_mkQ]

theorem oneProjection_surjective (M : Type u) [AddCommGroup M] [Module R M] (a : R) :
    Function.Surjective (oneProjection M a) := Submodule.mkQ_surjective _

theorem oneProjection_mulOperator (M : Type u) [AddCommGroup M] [Module R M]
    (a b : R) :
    (oneProjection M a).comp (mulOperator M b) =
      (mulOperator (oneQuotient M a) b).comp (oneProjection M a) := by
  ext v
  exact (oneProjection M a).map_smul b v

abbrev tripleIdeal (a b c : R) : Ideal R := Ideal.ofList [a, b, c]

abbrev quotient (a b c : R) := R ⧸ tripleIdeal a b c

abbrev d1 (a b c : R) :=
  koszulD1 (mulOperator R a) (mulOperator R b) (mulOperator R c)

abbrev d2 (a b c : R) :=
  koszulD2 (mulOperator R a) (mulOperator R b) (mulOperator R c)

abbrev d3 (a b c : R) :=
  koszulD3 (mulOperator R a) (mulOperator R b) (mulOperator R c)

theorem d1_range (a b c : R) :
    LinearMap.range (d1 a b c) = tripleIdeal a b c := by
  apply le_antisymm
  · rintro _ ⟨⟨r, s, t⟩, rfl⟩
    change a * r + (b * s + c * t) ∈ tripleIdeal a b c
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(1, 0, 0), by simp [d1, mulOperator]⟩
    · exact ⟨(0, 1, 0), by simp [d1, mulOperator]⟩
    · exact ⟨(0, 0, 1), by simp [d1, mulOperator]⟩

theorem d2_exact (a b c : R) (h : IsRegular R [a, b, c]) :
    LinearMap.range (d2 a b c) = LinearMap.ker (d1 a b c) := by
  have h₁ := (isRegular_cons_iff R a [b, c]).mp h
  have h₂ := (isRegular_cons_iff (oneQuotient R a) b [c]).mp h₁.2
  have h₃ := (isRegular_cons_iff (oneQuotient (oneQuotient R a) b) c []).mp h₂.2
  apply koszulD2_exact (mulOperator R a) (mulOperator R b) (mulOperator R c)
    (oneProjection R a) (mulOperator (oneQuotient R a) b)
    (mulOperator (oneQuotient R a) c)
    (mulOperator_commute R a b) (mulOperator_commute R a c)
    (mulOperator_commute R b c) h₁.1
    (oneProjection_surjective R a) (oneProjection_exact R a)
    (oneProjection_mulOperator R a b) (oneProjection_mulOperator R a c)
  exact regularPairRelation_exact
    (mulOperator (oneQuotient R a) b) (mulOperator (oneQuotient R a) c)
    (oneProjection (oneQuotient R a) b)
    (mulOperator (oneQuotient (oneQuotient R a) b) c)
    (mulOperator_commute (oneQuotient R a) b c) h₂.1
    (oneProjection_exact (oneQuotient R a) b)
    (oneProjection_mulOperator (oneQuotient R a) b c) h₃.1

theorem d3_exact (a b c : R) (h : IsRegular R [a, b, c]) :
    LinearMap.range (d3 a b c) = LinearMap.ker (d2 a b c) := by
  have h₁ := (isRegular_cons_iff R a [b, c]).mp h
  have h₂ := (isRegular_cons_iff (oneQuotient R a) b [c]).mp h₁.2
  exact koszulD3_exact (mulOperator R a) (mulOperator R b) (mulOperator R c)
    (oneProjection R a) (mulOperator (oneQuotient R a) b)
    (mulOperator_commute R a b) (mulOperator_commute R a c)
    (mulOperator_commute R b c) h₁.1 (oneProjection_exact R a)
    (oneProjection_mulOperator R a b) h₂.1

theorem d3_injective (a b c : R) (h : IsRegular R [a, b, c]) :
    Function.Injective (d3 a b c) :=
  koszulD3_injective _ _ _ ((isRegular_cons_iff R a [b, c]).mp h).1

def complexObject (n : ℕ) : ModuleCat R :=
  match n with
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R (KoszulTriple R)
  | 2 => ModuleCat.of R (KoszulTriple R)
  | 3 => ModuleCat.of R R
  | _ + 4 => ModuleCat.of R (Fin 0 → R)

def complexDifferential (a b c : R) : ∀ n, complexObject (R := R) (n+1) ⟶ complexObject n
  | 0 => ModuleCat.ofHom (d1 a b c)
  | 1 => ModuleCat.ofHom (d2 a b c)
  | 2 => ModuleCat.ofHom (d3 a b c)
  | _ + 3 => 0

theorem complexDifferential_sq (a b c : R) (n : ℕ) :
    complexDifferential a b c (n+1) ≫ complexDifferential a b c n = 0 := by
  rcases n with _ | _ | n
  · exact ModuleCat.hom_ext (koszulD1_comp_D2 _ _ _
      (mulOperator_commute R a b) (mulOperator_commute R a c) (mulOperator_commute R b c))
  · exact ModuleCat.hom_ext (koszulD2_comp_D3 _ _ _
      (mulOperator_commute R a b) (mulOperator_commute R a c) (mulOperator_commute R b c))
  · cases n with
    | zero =>
      apply ModuleCat.hom_ext
      change (d3 a b c).comp (0 : (Fin 0 → R) →ₗ[R] R) = 0
      apply LinearMap.ext
      intro v
      exact (d3 a b c).map_zero
    | succ n => rfl

def koszulComplex (a b c : R) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (complexObject (R := R)) (complexDifferential a b c)
    (complexDifferential_sq a b c)

theorem koszulComplex_exactAt_succ (a b c : R) (h : IsRegular R [a,b,c]) (n : ℕ) :
    (koszulComplex a b c).ExactAt (n+1) := by
  apply (HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)).2
  rw [ShortComplex.moduleCat_exact_iff]
  rcases n with _ | _ | _ | n
  · change ∀ v : KoszulTriple R, d1 a b c v = 0 → ∃ w, d2 a b c w = v
    intro v hv
    have hv' : v ∈ LinearMap.range (d2 a b c) := by
      rw [d2_exact a b c h]
      exact hv
    exact hv'
  · change ∀ v : KoszulTriple R, d2 a b c v = 0 → ∃ w, d3 a b c w = v
    intro v hv
    have hv' : v ∈ LinearMap.range (d3 a b c) := by
      rw [d3_exact a b c h]
      exact hv
    exact hv'
  · change ∀ v : R, d3 a b c v = 0 → ∃ _w : Fin 0 → R, (0 : R) = v
    intro v hv
    refine ⟨0, ?_⟩
    have hz : d3 a b c v = 0 := hv
    exact ((d3_injective a b c h) (hz.trans (map_zero _).symm)).symm
  · change ∀ v : Fin 0 → R, _
    intro v _
    refine ⟨0, ?_⟩
    exact funext (fun i => Fin.elim0 i)

theorem augmentation_comp_d1 (a b c : R) :
    (tripleIdeal a b c).mkQ.comp (d1 a b c) = 0 := by
  apply LinearMap.ext
  intro v
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← d1_range]
  exact ⟨v, rfl⟩

def koszulAugmentation (a b c : R) :
    koszulComplex a b c ⟶ (ChainComplex.single₀ (ModuleCat R)).obj
      (ModuleCat.of R (quotient a b c)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (tripleIdeal a b c).mkQ, by
      simpa [koszulComplex] using ModuleCat.hom_ext (augmentation_comp_d1 a b c)⟩

instance koszulComplex_projective (a b c : R) (n : ℕ) :
    Projective ((koszulComplex a b c).X n) := by
  rcases n with _ | _ | _ | _ | n <;>
    dsimp [koszulComplex, complexObject] <;> infer_instance

theorem augmentation_exact (a b c : R) :
    (ShortComplex.moduleCatMk (d1 a b c) (tripleIdeal a b c).mkQ
      (augmentation_comp_d1 a b c)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (d1 a b c) = LinearMap.ker (tripleIdeal a b c).mkQ
  rw [Submodule.ker_mkQ]
  exact d1_range a b c

/-- A projective resolution of the ACTUAL quotient by the given regular triple. -/
def koszulResolution (a b c : R) (h : IsRegular R [a,b,c]) :
    ProjectiveResolution (ModuleCat.of R (quotient a b c)) where
  complex := koszulComplex a b c
  π := koszulAugmentation a b c
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨augmentation_exact a b c, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)
            (by
              simp only [koszulAugmentation]
              apply ModuleCat.hom_ext
              rfl)
        · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact koszulComplex_exactAt_succ a b c h n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Standard mathlib derived tensor in the FIRST argument, without a Tor balance assumption. -/
abbrev TorFirst (X Y : ModuleCat R) (n : ℕ) : ModuleCat R :=
  ((CategoryTheory.Tor' (ModuleCat R) n).obj X).obj Y

/-- Compute genuine first-variable derived tensor using the proved Koszul resolution. -/
def torFirstIsoKoszulTensor (a b c : R) (h : IsRegular R [a,b,c])
    (Y : ModuleCat R) (n : ℕ) :
    TorFirst (ModuleCat.of R (quotient a b c)) Y n ≅
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).obj
        (((((CategoryTheory.MonoidalCategory.tensoringRight (ModuleCat R)).obj Y).mapHomologicalComplex
          (ComplexShape.down ℕ))).obj (koszulComplex a b c)) :=
  (koszulResolution a b c h).isoLeftDerivedObj
    ((CategoryTheory.MonoidalCategory.tensoringRight (ModuleCat R)).obj Y) n

section TensorCoordinates

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- The tensor coordinates are the same ordered triples as in `KoszulThree`. -/
def tensorTripleEquiv : TensorProduct R (KoszulTriple R) M ≃ₗ[R] KoszulTriple M :=
  (TensorProduct.prodLeft R R R (R × R) M).trans
    ((TensorProduct.lid R M).prodCongr
      ((TensorProduct.prodLeft R R R R M).trans
        ((TensorProduct.lid R M).prodCongr (TensorProduct.lid R M))))

@[simp] theorem tensorTripleEquiv_tmul (v : KoszulTriple R) (m : M) :
    tensorTripleEquiv M (v ⊗ₜ[R] m) = (v.1 • m, v.2.1 • m, v.2.2 • m) := by
  rcases v with ⟨r,s,t⟩
  simp [tensorTripleEquiv]

abbrev moduleD1 (a b c : R) :=
  koszulD1 (mulOperator M a) (mulOperator M b) (mulOperator M c)

abbrev moduleD2 (a b c : R) :=
  koszulD2 (mulOperator M a) (mulOperator M b) (mulOperator M c)

abbrev moduleD3 (a b c : R) :=
  koszulD3 (mulOperator M a) (mulOperator M b) (mulOperator M c)

def moduleComplexObject (n : ℕ) : ModuleCat R :=
  match n with
  | 0 => ModuleCat.of R M
  | 1 => ModuleCat.of R (KoszulTriple M)
  | 2 => ModuleCat.of R (KoszulTriple M)
  | 3 => ModuleCat.of R M
  | _ + 4 => ModuleCat.of R (Fin 0 → M)

def moduleComplexDifferential (a b c : R) :
    ∀ n, moduleComplexObject (R := R) M (n+1) ⟶ moduleComplexObject (R := R) M n
  | 0 => ModuleCat.ofHom (moduleD1 M a b c)
  | 1 => ModuleCat.ofHom (moduleD2 M a b c)
  | 2 => ModuleCat.ofHom (moduleD3 M a b c)
  | _ + 3 => 0

theorem moduleComplexDifferential_sq (a b c : R) (n : ℕ) :
    moduleComplexDifferential M a b c (n+1) ≫
      moduleComplexDifferential M a b c n = 0 := by
  rcases n with _ | _ | n
  · exact ModuleCat.hom_ext (koszulD1_comp_D2 _ _ _
      (mulOperator_commute M a b) (mulOperator_commute M a c) (mulOperator_commute M b c))
  · exact ModuleCat.hom_ext (koszulD2_comp_D3 _ _ _
      (mulOperator_commute M a b) (mulOperator_commute M a c) (mulOperator_commute M b c))
  · cases n with
    | zero =>
      apply ModuleCat.hom_ext
      change (moduleD3 M a b c).comp (0 : (Fin 0 → M) →ₗ[R] M) = 0
      apply LinearMap.ext
      intro v
      exact (moduleD3 M a b c).map_zero
    | succ n => rfl

/-- The concrete complex of multiplication by `a,b,c` on the actual module `M`. -/
def moduleKoszulComplex (a b c : R) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (moduleComplexObject (R := R) M) (moduleComplexDifferential M a b c)
    (moduleComplexDifferential_sq M a b c)

def tensorCoordinateIso (n : ℕ) :
    ((MonoidalCategory.tensoringRight (ModuleCat R)).obj (ModuleCat.of R M)).obj
      (complexObject (R := R) n) ≅ moduleComplexObject (R := R) M n :=
  match n with
  | 0 => (TensorProduct.lid R M).toModuleIso
  | 1 => (tensorTripleEquiv M).toModuleIso
  | 2 => (tensorTripleEquiv M).toModuleIso
  | 3 => (TensorProduct.lid R M).toModuleIso
  | _ + 4 => (LinearEquiv.ofSubsingleton
      (TensorProduct R (Fin 0 → R) M) (Fin 0 → M)).toModuleIso

theorem tensorCoordinateIso_comm (a b c : R) (n : ℕ) :
    (tensorCoordinateIso M (n+1)).hom ≫ moduleComplexDifferential M a b c n =
      ((MonoidalCategory.tensoringRight (ModuleCat R)).obj (ModuleCat.of R M)).map
        (complexDifferential a b c n) ≫ (tensorCoordinateIso M n).hom := by
  rcases n with _ | _ | _ | n
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v m
    change KoszulTriple R at v
    change M at m
    change moduleD1 M a b c (tensorTripleEquiv M (v ⊗ₜ[R] m)) =
      (TensorProduct.lid R M) (d1 a b c v ⊗ₜ[R] m)
    rcases v with ⟨r,s,t⟩
    simp [moduleD1, d1, mulOperator, add_smul, smul_smul, mul_comm]
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v m
    change KoszulTriple R at v
    change M at m
    change moduleD2 M a b c (tensorTripleEquiv M (v ⊗ₜ[R] m)) =
      tensorTripleEquiv M (d2 a b c v ⊗ₜ[R] m)
    rcases v with ⟨r,s,t⟩
    simp [moduleD2, d2, mulOperator, sub_smul, add_smul, smul_smul, mul_comm]
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r m
    change R at r
    change M at m
    change moduleD3 M a b c ((TensorProduct.lid R M) (r ⊗ₜ[R] m)) =
      tensorTripleEquiv M (d3 a b c r ⊗ₜ[R] m)
    simp [moduleD3, d3, mulOperator, smul_smul, mul_comm]
  · simp [moduleComplexDifferential, complexDifferential]

/-- Tensoring the actual free resolution gives the literal multiplication complex. -/
def koszulTensorIso (a b c : R) :
    ((((MonoidalCategory.tensoringRight (ModuleCat R)).obj (ModuleCat.of R M)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (koszulComplex a b c)) ≅ moduleKoszulComplex M a b c :=
  HomologicalComplex.Hom.isoOfComponents (tensorCoordinateIso M) (by
    intro i j hij
    change j+1 = i at hij
    subst i
    simpa only [moduleKoszulComplex, koszulComplex, Functor.mapHomologicalComplex_obj_d,
      ChainComplex.of_d] using tensorCoordinateIso_comm M a b c j)

/-- Genuine derived tensor, identified with the concrete three multiplication maps. -/
def torFirstIsoModuleKoszul (a b c : R) (h : IsRegular R [a,b,c]) (n : ℕ) :
    TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) n ≅
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).obj
        (moduleKoszulComplex M a b c) :=
  (torFirstIsoKoszulTensor a b c h (ModuleCat.of R M) n).trans
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
      (koszulTensorIso M a b c))

/-- The exact involution that aligns the exterior coordinates with the skew certificate. -/
def reverseSignEquiv : KoszulTriple M ≃ₗ[R] KoszulTriple M where
  toFun v := (v.2.2, -v.2.1, v.1)
  invFun v := (v.2.2, -v.2.1, v.1)
  left_inv v := by rcases v with ⟨r,s,t⟩; simp
  right_inv v := by rcases v with ⟨r,s,t⟩; simp
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' r v := by ext <;> simp

@[simp] theorem reverseSignEquiv_apply (v : KoszulTriple M) :
    reverseSignEquiv (R := R) M v = (v.2.2, -v.2.1, v.1) := rfl

/-- Postcomposing the standard middle differential by `reverseSignEquiv` gives
the displayed skew block matrix `[[0,a,b],[-a,0,c],[-b,-c,0]]`.
This is a rank comparison, not a claim that the three rank certificates form a complex. -/
theorem reverseSign_moduleD2 (a b c : R) (v : KoszulTriple M) :
    reverseSignEquiv (R := R) M (moduleD2 M a b c v) =
      (a • v.2.1 + b • v.2.2, -a • v.1 + c • v.2.2,
        -b • v.1 - c • v.2.1) := by
  simp [moduleD2, mulOperator, sub_eq_add_neg, add_comm]

/-- The same invertible output coordinates send the last differential to the
vertical stack of the three multiplication maps. -/
theorem reverseSign_moduleD3 (a b c : R) (m : M) :
    reverseSignEquiv (R := R) M (moduleD3 M a b c m) = (a • m, b • m, c • m) := by
  simp [moduleD3, mulOperator]

def moduleKoszulShort1 (a b c : R) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (moduleD2 M a b c) (moduleD1 M a b c)
    (koszulD1_comp_D2 _ _ _ (mulOperator_commute M a b)
      (mulOperator_commute M a c) (mulOperator_commute M b c))

/-- The actual image of `d2` in `ker d1`, rather than an abstract subspace of
the expected dimension. -/
abbrev moduleD2ToCycles (a b c : R) :
    KoszulTriple M →ₗ[R] LinearMap.ker (moduleD1 M a b c) :=
  (moduleKoszulShort1 M a b c).moduleCatToCycles

/-- The literal kernel/image quotient of the actual multiplication maps. -/
abbrev moduleH1 (a b c : R) :=
  LinearMap.ker (moduleD1 M a b c) ⧸ LinearMap.range (moduleD2ToCycles M a b c)

def moduleKoszulShort1Iso (a b c : R) :
    (moduleKoszulComplex M a b c).sc' 2 1 0 ≅ moduleKoszulShort1 M a b c :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)

/-- Abstract homology is explicitly the genuine `ker(d1)/im(d2)`. -/
def moduleKoszulHomologyOneIso (a b c : R) :
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) 1).obj
      (moduleKoszulComplex M a b c) ≅ ModuleCat.of R (moduleH1 M a b c) :=
  ((moduleKoszulComplex M a b c).homologyIsoSc' 2 1 0 (by simp) (by simp)).trans
    ((ShortComplex.homologyMapIso (moduleKoszulShort1Iso M a b c)).trans
      (moduleKoszulShort1 M a b c).moduleCatHomologyIso)

/-- First-variable derived tensor of the actual quotient, with no hidden Tor
balance assumption, computed as the concrete kernel/image quotient. -/
def torFirstOneIsoKernelImage (a b c : R) (h : IsRegular R [a,b,c]) :
    TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 1 ≅
      ModuleCat.of R (moduleH1 M a b c) :=
  (torFirstIsoModuleKoszul M a b c h 1).trans (moduleKoszulHomologyOneIso M a b c)

section FieldDimensions

variable (K : Type u) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
  [Module.Finite K M]

open scoped ModuleCat.Algebra

/-- The rank calculation is over the coefficient field, while the homology is
the actual quotient of `R`-modules. -/
theorem moduleH1_finrank (a b c : R) :
    Module.finrank K (moduleH1 M a b c) =
      3 * Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD1 M a b c).restrictScalars K)) -
        Module.finrank K (LinearMap.range ((moduleD2 M a b c).restrictScalars K)) := by
  let f := (moduleD2ToCycles M a b c).restrictScalars K
  let g := (moduleD2 M a b c).restrictScalars K
  let d := (moduleD1 M a b c).restrictScalars K
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext v
    change (moduleD2ToCycles M a b c v = 0) ↔ moduleD2 M a b c v = 0
    exact Subtype.ext_iff
  have hfg : Module.finrank K (LinearMap.range f) =
      Module.finrank K (LinearMap.range g) := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    rw [hk] at hf
    omega
  let : Module.Finite K (LinearMap.ker (moduleD1 M a b c)) :=
    Module.Finite.of_injective
      ((LinearMap.ker (moduleD1 M a b c)).subtype.restrictScalars K)
      (Submodule.injective_subtype _)
  have hq := Submodule.finrank_quotient (R := K)
    (LinearMap.range (moduleD2ToCycles M a b c))
  change Module.finrank K (moduleH1 M a b c) =
    Module.finrank K (LinearMap.ker d) - Module.finrank K (LinearMap.range f) at hq
  rw [hq, hfg]
  have hd := d.finrank_range_add_finrank_ker
  have htriple : Module.finrank K (KoszulTriple M) = 3 * Module.finrank K M := by
    simp only [KoszulTriple, Module.finrank_prod]
    omega
  rw [htriple] at hd
  change Module.finrank K (LinearMap.ker d) - Module.finrank K (LinearMap.range g) =
    3 * Module.finrank K M - Module.finrank K (LinearMap.range d) -
      Module.finrank K (LinearMap.range g)
  omega

/-- The coefficient-field linear equivalence obtained from the actual
`R`-linear derived-tensor comparison. -/
def torFirstOneFieldEquiv (a b c : R) (h : IsRegular R [a,b,c]) :
    TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 1 ≃ₗ[K]
      moduleH1 M a b c :=
  (torFirstOneIsoKernelImage M a b c h).toLinearEquiv.restrictScalars K

/-- The genuine derived first-variable Tor dimension from the actual two
finite differentials. No Tor balance or numerical homology proxy is used. -/
theorem torFirstOne_finrank (a b c : R) (h : IsRegular R [a,b,c]) :
    Module.finrank K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 1) =
      3 * Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD1 M a b c).restrictScalars K)) -
        Module.finrank K (LinearMap.range ((moduleD2 M a b c).restrictScalars K)) := by
  rw [(torFirstOneFieldEquiv M K a b c h).finrank_eq]
  exact moduleH1_finrank M K a b c

end FieldDimensions

end TensorCoordinates

end Gerstenhaber.LocalTorCounterexample
