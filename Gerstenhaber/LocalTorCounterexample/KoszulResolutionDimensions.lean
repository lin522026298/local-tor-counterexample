module

public import Gerstenhaber.LocalTorCounterexample.KoszulResolution

/-!
All degrees of genuine first-variable derived tensor for the proved actual
regular-triple resolution. The formulas use the three actual multiplication
differentials and do not assume self-duality or a balanced-Tor isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Gerstenhaber.LocalTorCounterexample

open CategoryTheory CategoryTheory.Limits
open Gerstenhaber.CanonicalSyzygy
open RingTheory.Sequence
open scoped ModuleCat.Algebra

universe u

variable {R : Type u} [CommRing R]

section LinearPair

variable {K U V W : Type u} [Field K] [Algebra K R]
  [AddCommGroup U] [Module R U] [Module K U] [IsScalarTower K R U]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower K R V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower K R W]
  [Module.Finite K U] [Module.Finite K V]

/-- A field dimension calculation for the actual kernel/image quotient of two
composable `R`-linear maps. The left side is categorical module homology. -/
theorem linearPairHomology_finrank (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hfg : g.comp f = 0) :
    Module.finrank K (ShortComplex.moduleCatMk f g hfg).homology =
      Module.finrank K V - Module.finrank K (LinearMap.range (f.restrictScalars K)) -
        Module.finrank K (LinearMap.range (g.restrictScalars K)) := by
  let S := ShortComplex.moduleCatMk f g hfg
  let fc : U →ₗ[R] LinearMap.ker g :=
    f.codRestrict _ (fun v => show g (f v) = 0 from DFunLike.congr_fun hfg v)
  let f' := fc.restrictScalars K
  let f₀ := f.restrictScalars K
  let g₀ := g.restrictScalars K
  have hk : LinearMap.ker f' = LinearMap.ker f₀ := by
    ext v
    change (fc v = 0) ↔ f v = 0
    exact Subtype.ext_iff
  have hf : Module.finrank K (LinearMap.range f') =
      Module.finrank K (LinearMap.range f₀) := by
    have h₁ := f'.finrank_range_add_finrank_ker
    have h₂ := f₀.finrank_range_add_finrank_ker
    rw [hk] at h₁
    omega
  let : Module.Finite K (LinearMap.ker g) :=
    Module.Finite.of_injective ((LinearMap.ker g).subtype.restrictScalars K)
      (Submodule.injective_subtype _)
  have hq := Submodule.finrank_quotient (R := K) (LinearMap.range fc)
  change Module.finrank K (LinearMap.ker g ⧸ LinearMap.range fc) =
    Module.finrank K (LinearMap.ker g₀) - Module.finrank K (LinearMap.range f') at hq
  let e : S.homology ≅ ModuleCat.of R (LinearMap.ker g ⧸ LinearMap.range fc) :=
    S.moduleCatHomologyIso
  let eK : S.homology ≃ₗ[K] (LinearMap.ker g ⧸ LinearMap.range fc) :=
    e.toLinearEquiv.restrictScalars K
  rw [eK.finrank_eq]
  rw [hq, hf]
  have hg := g₀.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.ker g₀) - Module.finrank K (LinearMap.range f₀) =
    Module.finrank K V - Module.finrank K (LinearMap.range f₀) -
      Module.finrank K (LinearMap.range g₀)
  omega

omit [Module.Finite K U] [Module K U] [IsScalarTower K R U]
  [Module K W] [IsScalarTower K R W] in
theorem linearPairHomology_finite (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hfg : g.comp f = 0) :
    Module.Finite K (ShortComplex.moduleCatMk f g hfg).homology := by
  let S := ShortComplex.moduleCatMk f g hfg
  let fc : U →ₗ[R] LinearMap.ker g :=
    f.codRestrict _ (fun v => show g (f v) = 0 from DFunLike.congr_fun hfg v)
  let : Module.Finite K (LinearMap.ker g) :=
    Module.Finite.of_injective ((LinearMap.ker g).subtype.restrictScalars K)
      (Submodule.injective_subtype _)
  let : Module.Finite K (LinearMap.ker g ⧸ LinearMap.range fc) :=
    Module.Finite.of_surjective ((LinearMap.range fc).mkQ.restrictScalars K)
      (Submodule.mkQ_surjective _)
  let e : S.homology ≅ ModuleCat.of R (LinearMap.ker g ⧸ LinearMap.range fc) :=
    S.moduleCatHomologyIso
  let eK : S.homology ≃ₗ[K] (LinearMap.ker g ⧸ LinearMap.range fc) :=
    e.toLinearEquiv.restrictScalars K
  exact Module.Finite.of_injective eK.toLinearMap eK.injective

end LinearPair

variable (M : Type u) [AddCommGroup M] [Module R M]

def moduleKoszulShort0 (a b c : R) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (moduleD1 M a b c) (0 : M →ₗ[R] M) (by simp)

def moduleKoszulShort2 (a b c : R) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (moduleD3 M a b c) (moduleD2 M a b c)
    (koszulD2_comp_D3 _ _ _ (mulOperator_commute M a b)
      (mulOperator_commute M a c) (mulOperator_commute M b c))

def moduleKoszulShort3 (a b c : R) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (0 : (Fin 0 → M) →ₗ[R] M) (moduleD3 M a b c) (by simp)

def moduleKoszulShort0Iso (a b c : R) :
    (moduleKoszulComplex M a b c).sc' 1 0 0 ≅ moduleKoszulShort0 M a b c :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)

def moduleKoszulShort2Iso (a b c : R) :
    (moduleKoszulComplex M a b c).sc' 3 2 1 ≅ moduleKoszulShort2 M a b c :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)

def moduleKoszulShort3Iso (a b c : R) :
    (moduleKoszulComplex M a b c).sc' 4 3 2 ≅ moduleKoszulShort3 M a b c :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl)

def moduleKoszulHomologyZeroIso (a b c : R) :
    (moduleKoszulComplex M a b c).homology 0 ≅ (moduleKoszulShort0 M a b c).homology :=
  ((moduleKoszulComplex M a b c).homologyIsoSc' 1 0 0 (by simp) (by simp)).trans
    (ShortComplex.homologyMapIso (moduleKoszulShort0Iso M a b c))

def moduleKoszulHomologyTwoIso (a b c : R) :
    (moduleKoszulComplex M a b c).homology 2 ≅ (moduleKoszulShort2 M a b c).homology :=
  ((moduleKoszulComplex M a b c).homologyIsoSc' 3 2 1 (by simp) (by simp)).trans
    (ShortComplex.homologyMapIso (moduleKoszulShort2Iso M a b c))

def moduleKoszulHomologyOneShortIso (a b c : R) :
    (moduleKoszulComplex M a b c).homology 1 ≅ (moduleKoszulShort1 M a b c).homology :=
  ((moduleKoszulComplex M a b c).homologyIsoSc' 2 1 0 (by simp) (by simp)).trans
    (ShortComplex.homologyMapIso (moduleKoszulShort1Iso M a b c))

def moduleKoszulHomologyThreeIso (a b c : R) :
    (moduleKoszulComplex M a b c).homology 3 ≅ (moduleKoszulShort3 M a b c).homology :=
  ((moduleKoszulComplex M a b c).homologyIsoSc' 4 3 2 (by simp) (by simp)).trans
    (ShortComplex.homologyMapIso (moduleKoszulShort3Iso M a b c))

theorem moduleKoszulComplex_exactAt_high (a b c : R) (n : ℕ) :
    (moduleKoszulComplex M a b c).ExactAt (n+4) := by
  apply (HomologicalComplex.exactAt_iff' _ (n+5) (n+4) (n+3)
    (by simp [Nat.add_assoc]) (by simp)).2
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ v : Fin 0 → M, _
  intro v _
  refine ⟨0, ?_⟩
  exact funext (fun i => Fin.elim0 i)

/-- The actual derived module vanishes in degrees at least four. -/
theorem torFirst_high_isZero (a b c : R) (h : IsRegular R [a,b,c]) (n : ℕ) :
    IsZero (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) (n+4)) :=
  IsZero.of_iso (moduleKoszulComplex_exactAt_high M a b c n).isZero_homology
    (torFirstIsoModuleKoszul M a b c h (n+4))

section FieldDimensions

variable (K : Type u) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
  [Module.Finite K M]

theorem moduleKoszulHomologyZero_finrank (a b c : R) :
    Module.finrank K ((moduleKoszulComplex M a b c).homology 0) =
      Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD1 M a b c).restrictScalars K)) := by
  rw [((moduleKoszulHomologyZeroIso M a b c).toLinearEquiv.restrictScalars K).finrank_eq]
  have hz : Module.finrank K (LinearMap.range ((0 : M →ₗ[R] M).restrictScalars K)) = 0 := by
    change Module.finrank K (LinearMap.range (0 : M →ₗ[K] M)) = 0
    rw [LinearMap.range_zero]
    exact finrank_bot K M
  have hp := linearPairHomology_finrank (K := K) (moduleD1 M a b c)
    (0 : M →ₗ[R] M) (by simp)
  rw [hz, Nat.sub_zero] at hp
  exact hp

theorem moduleKoszulHomologyTwo_finrank (a b c : R) :
    Module.finrank K ((moduleKoszulComplex M a b c).homology 2) =
      3 * Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD2 M a b c).restrictScalars K)) -
        Module.finrank K (LinearMap.range ((moduleD3 M a b c).restrictScalars K)) := by
  rw [((moduleKoszulHomologyTwoIso M a b c).toLinearEquiv.restrictScalars K).finrank_eq]
  have hp := linearPairHomology_finrank (K := K) (moduleD3 M a b c) (moduleD2 M a b c)
    (koszulD2_comp_D3 _ _ _ (mulOperator_commute M a b)
      (mulOperator_commute M a c) (mulOperator_commute M b c))
  have ht : Module.finrank K (KoszulTriple M) = 3 * Module.finrank K M := by
    simp only [KoszulTriple, Module.finrank_prod]
    omega
  change Module.finrank K (moduleKoszulShort2 M a b c).homology = _ at hp
  rw [ht] at hp
  omega

theorem moduleKoszulHomologyThree_finrank (a b c : R) :
    Module.finrank K ((moduleKoszulComplex M a b c).homology 3) =
      Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD3 M a b c).restrictScalars K)) := by
  rw [((moduleKoszulHomologyThreeIso M a b c).toLinearEquiv.restrictScalars K).finrank_eq]
  have hz : Module.finrank K
      (LinearMap.range ((0 : (Fin 0 → M) →ₗ[R] M).restrictScalars K)) = 0 := by
    change Module.finrank K (LinearMap.range (0 : (Fin 0 → M) →ₗ[K] M)) = 0
    rw [LinearMap.range_zero]
    exact finrank_bot K M
  have hp := linearPairHomology_finrank (K := K) (0 : (Fin 0 → M) →ₗ[R] M)
    (moduleD3 M a b c) (by simp)
  rw [hz, Nat.sub_zero] at hp
  exact hp

theorem torFirstZero_finrank (a b c : R) (h : IsRegular R [a,b,c]) :
    Module.finrank K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 0) =
      Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD1 M a b c).restrictScalars K)) := by
  rw [((torFirstIsoModuleKoszul M a b c h 0).toLinearEquiv.restrictScalars K).finrank_eq]
  exact moduleKoszulHomologyZero_finrank M K a b c

theorem torFirstTwo_finrank (a b c : R) (h : IsRegular R [a,b,c]) :
    Module.finrank K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 2) =
      3 * Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD2 M a b c).restrictScalars K)) -
        Module.finrank K (LinearMap.range ((moduleD3 M a b c).restrictScalars K)) := by
  rw [((torFirstIsoModuleKoszul M a b c h 2).toLinearEquiv.restrictScalars K).finrank_eq]
  exact moduleKoszulHomologyTwo_finrank M K a b c

theorem torFirstThree_finrank (a b c : R) (h : IsRegular R [a,b,c]) :
    Module.finrank K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) 3) =
      Module.finrank K M -
        Module.finrank K (LinearMap.range ((moduleD3 M a b c).restrictScalars K)) := by
  rw [((torFirstIsoModuleKoszul M a b c h 3).toLinearEquiv.restrictScalars K).finrank_eq]
  exact moduleKoszulHomologyThree_finrank M K a b c

/-- All homology modules of the literal complex are actually finite over the
coefficient field. A numerical `finrank` equality alone is not used for this. -/
theorem moduleKoszulHomology_finite (a b c : R) (n : ℕ) :
    Module.Finite K ((moduleKoszulComplex M a b c).homology n) := by
  rcases n with _ | _ | _ | _ | n
  · let : Module.Finite K (moduleKoszulShort0 M a b c).homology :=
      linearPairHomology_finite (K := K) (moduleD1 M a b c) (0 : M →ₗ[R] M) (by simp)
    let e := (moduleKoszulHomologyZeroIso M a b c).toLinearEquiv.restrictScalars K
    exact Module.Finite.of_injective e.toLinearMap e.injective
  · let : Module.Finite K (moduleKoszulShort1 M a b c).homology :=
      linearPairHomology_finite (K := K) (moduleD2 M a b c) (moduleD1 M a b c)
        (koszulD1_comp_D2 _ _ _ (mulOperator_commute M a b)
          (mulOperator_commute M a c) (mulOperator_commute M b c))
    let e := (moduleKoszulHomologyOneShortIso M a b c).toLinearEquiv.restrictScalars K
    exact Module.Finite.of_injective e.toLinearMap e.injective
  · let : Module.Finite K (moduleKoszulShort2 M a b c).homology :=
      linearPairHomology_finite (K := K) (moduleD3 M a b c) (moduleD2 M a b c)
        (koszulD2_comp_D3 _ _ _ (mulOperator_commute M a b)
          (mulOperator_commute M a c) (mulOperator_commute M b c))
    let e := (moduleKoszulHomologyTwoIso M a b c).toLinearEquiv.restrictScalars K
    exact Module.Finite.of_injective e.toLinearMap e.injective
  · let : Module.Finite K (moduleKoszulShort3 M a b c).homology :=
      linearPairHomology_finite (K := K) (0 : (Fin 0 → M) →ₗ[R] M)
        (moduleD3 M a b c) (by simp)
    let e := (moduleKoszulHomologyThreeIso M a b c).toLinearEquiv.restrictScalars K
    exact Module.Finite.of_injective e.toLinearMap e.injective
  · have : Subsingleton ((moduleKoszulComplex M a b c).homology (n+4)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (moduleKoszulComplex_exactAt_high M a b c n).isZero_homology
    exact Module.Finite.of_surjective (0 : K →ₗ[K]
      (moduleKoszulComplex M a b c).homology (n+4))
      (fun v => ⟨0, Subsingleton.elim _ _⟩)

/-- Actual coefficient-field finiteness of the genuine derived tensor modules. -/
theorem torFirst_finite (a b c : R) (h : IsRegular R [a,b,c]) (n : ℕ) :
    Module.Finite K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) n) := by
  let : Module.Finite K ((moduleKoszulComplex M a b c).homology n) :=
    moduleKoszulHomology_finite M K a b c n
  let e : TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) n ≃ₗ[K]
      (moduleKoszulComplex M a b c).homology n :=
    (torFirstIsoModuleKoszul M a b c h n).toLinearEquiv.restrictScalars K
  exact Module.Finite.of_injective e.toLinearMap e.injective

omit [Module K M] [IsScalarTower K R M] [Module.Finite K M] in
theorem torFirst_high_finrank (a b c : R) (h : IsRegular R [a,b,c]) (n : ℕ) :
    Module.finrank K (TorFirst (ModuleCat.of R (quotient a b c)) (ModuleCat.of R M) (n+4)) = 0 := by
  have : Subsingleton (TorFirst (ModuleCat.of R (quotient a b c))
      (ModuleCat.of R M) (n+4)) :=
    ModuleCat.isZero_iff_subsingleton.mp (torFirst_high_isZero M a b c h n)
  exact Module.finrank_zero_of_subsingleton

end FieldDimensions

end Gerstenhaber.LocalTorCounterexample
