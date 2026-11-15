module

public import Gerstenhaber.LocalTorCounterexample.RegularSource
public import Gerstenhaber.LocalTorCounterexample.Model16Data
public import Mathlib.RingTheory.Localization.Ideal
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.RingTheory.OreLocalization.Ring
import all Mathlib.GroupTheory.OreLocalization.Basic

/-!
The actual four-variable polynomial/local quotient by the four squares is
isomorphic to the commutative nested-dual-number model. The inverse polynomial
map is built with the universal property of the dual numbers. Localization is
justified by the actual constant term of every denominator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample

open Model16

def quadBoxRelations : List P := [x ^ 2, y ^ 2, z ^ 2, w ^ 2]
def q16Ideal : Ideal P := Ideal.ofList quadBoxRelations
abbrev polyQuotient16 := P ⧸ q16Ideal

def polyToC16 : P →ₐ[ℚ] C16 := MvPolynomial.aeval ![cx, cy, cz, cw]

@[simp] theorem polyToC16_x : polyToC16 x = cx := by simp [polyToC16, x]
@[simp] theorem polyToC16_y : polyToC16 y = cy := by simp [polyToC16, y]
@[simp] theorem polyToC16_z : polyToC16 z = cz := by simp [polyToC16, z]
@[simp] theorem polyToC16_w : polyToC16 w = cw := by simp [polyToC16, w]

theorem q16Ideal_le_ker : q16Ideal ≤ RingHom.ker polyToC16 := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [quadBoxRelations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp [RingHom.mem_ker, cx_sq, cy_sq, cz_sq, cw_sq]

def polyQuotientToC16 : polyQuotient16 →ₐ[ℚ] C16 :=
  Ideal.Quotient.liftₐ q16Ideal polyToC16 (fun _ hp => q16Ideal_le_ker hp)

@[simp] theorem polyQuotientToC16_mk (p : P) :
    polyQuotientToC16 (Ideal.Quotient.mk q16Ideal p) = polyToC16 p := rfl

def squareZeroLift {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (e : B) (he : e ^ 2 = 0) :
    DualNumber A →ₐ[ℚ] B :=
  DualNumber.lift ⟨(f, e), by simpa only [pow_two] using he,
    fun _ => Commute.all _ _⟩

@[simp] theorem squareZeroLift_inl {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (e : B) (he : e ^ 2 = 0) (a : A) :
    squareZeroLift f e he (TrivSqZeroExt.inl a) = f a := by
  simp [squareZeroLift]

@[simp] theorem squareZeroLift_eps {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (e : B) (he : e ^ 2 = 0) :
    squareZeroLift f e he DualNumber.eps = e := by
  simp [squareZeroLift]

theorem boxQuotient_square (p : P) (hp : p ^ 2 ∈ quadBoxRelations) :
    (Ideal.Quotient.mk q16Ideal p) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

def inverseW : DualNumber ℚ →ₐ[ℚ] polyQuotient16 :=
  squareZeroLift (Algebra.ofId ℚ polyQuotient16) (Ideal.Quotient.mk q16Ideal w)
    (boxQuotient_square w (by simp [quadBoxRelations]))

def inverseZ : DualNumber (DualNumber ℚ) →ₐ[ℚ] polyQuotient16 :=
  squareZeroLift inverseW (Ideal.Quotient.mk q16Ideal z)
    (boxQuotient_square z (by simp [quadBoxRelations]))

def inverseY : DualNumber (DualNumber (DualNumber ℚ)) →ₐ[ℚ] polyQuotient16 :=
  squareZeroLift inverseZ (Ideal.Quotient.mk q16Ideal y)
    (boxQuotient_square y (by simp [quadBoxRelations]))

def c16ToPolyQuotient : C16 →ₐ[ℚ] polyQuotient16 :=
  squareZeroLift inverseY (Ideal.Quotient.mk q16Ideal x)
    (boxQuotient_square x (by simp [quadBoxRelations]))

@[simp] theorem c16ToPolyQuotient_cx :
    c16ToPolyQuotient cx = Ideal.Quotient.mk q16Ideal x := by
  simp [c16ToPolyQuotient, cx]

@[simp] theorem c16ToPolyQuotient_cy :
    c16ToPolyQuotient cy = Ideal.Quotient.mk q16Ideal y := by
  simp [c16ToPolyQuotient, inverseY, cy]

@[simp] theorem c16ToPolyQuotient_cz :
    c16ToPolyQuotient cz = Ideal.Quotient.mk q16Ideal z := by
  simp [c16ToPolyQuotient, inverseY, inverseZ, cz]

@[simp] theorem c16ToPolyQuotient_cw :
    c16ToPolyQuotient cw = Ideal.Quotient.mk q16Ideal w := by
  simp [c16ToPolyQuotient, inverseY, inverseZ, inverseW, cw]

theorem dualAlgHom_ext {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] {f g : DualNumber A →ₐ[ℚ] B}
    (h₀ : f.comp (TrivSqZeroExt.inlAlgHom ℚ A A) =
      g.comp (TrivSqZeroExt.inlAlgHom ℚ A A))
    (hε : f DualNumber.eps = g DualNumber.eps) : f = g := by
  apply DualNumber.lift.symm.injective
  apply Subtype.ext
  exact Prod.ext h₀ hε

/-- The four actual square-zero coordinates determine a homomorphism from C16. -/
theorem c16AlgHom_ext {B : Type*} [CommRing B] [Algebra ℚ B]
    {f g : C16 →ₐ[ℚ] B} (hx : f cx = g cx) (hy : f cy = g cy)
    (hz : f cz = g cz) (hw : f cw = g cw) : f = g := by
  apply dualAlgHom_ext
  · apply dualAlgHom_ext
    · apply dualAlgHom_ext
      · apply DualNumber.algHom_ext
        simpa [AlgHom.comp_apply, cw, TrivSqZeroExt.inlAlgHom_apply] using hw
      · simpa [AlgHom.comp_apply, cz, TrivSqZeroExt.inlAlgHom_apply] using hz
    · simpa [AlgHom.comp_apply, cy, TrivSqZeroExt.inlAlgHom_apply] using hy
  · exact hx

theorem inverse_comp_polyToC16 :
    c16ToPolyQuotient.comp polyToC16 = Ideal.Quotient.mkₐ ℚ q16Ideal := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change c16ToPolyQuotient (polyToC16 x) = Ideal.Quotient.mk q16Ideal x
    simp
  · change c16ToPolyQuotient (polyToC16 y) = Ideal.Quotient.mk q16Ideal y
    simp
  · change c16ToPolyQuotient (polyToC16 z) = Ideal.Quotient.mk q16Ideal z
    simp
  · change c16ToPolyQuotient (polyToC16 w) = Ideal.Quotient.mk q16Ideal w
    simp

/-- The global quotient is the ACTUAL four-square polynomial quotient. -/
def polyQuotientEquiv16 : polyQuotient16 ≃ₐ[ℚ] C16 :=
  { polyQuotientToC16 with
    invFun := c16ToPolyQuotient
    left_inv := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact AlgHom.congr_fun inverse_comp_polyToC16 p
    right_inv := by
      have h : polyQuotientToC16.comp c16ToPolyQuotient = AlgHom.id ℚ C16 := by
        apply c16AlgHom_ext <;> simp
      intro c
      exact AlgHom.congr_fun h c }

@[simp] theorem polyQuotientEquiv16_mk (p : P) :
    polyQuotientEquiv16 (Ideal.Quotient.mk q16Ideal p) = polyToC16 p := rfl

theorem polyToC16_surjective : Function.Surjective polyToC16 := by
  intro c
  obtain ⟨q, hq⟩ := polyQuotientEquiv16.surjective c
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨p, hq⟩

theorem polyToC16_ker : RingHom.ker polyToC16 = q16Ideal := by
  apply le_antisymm
  · intro p hp
    change polyToC16 p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply polyQuotientEquiv16.injective
    simpa only [polyQuotientEquiv16_mk, map_zero] using hp
  · exact q16Ideal_le_ker

def residueC16 : C16 →ₐ[ℚ] ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp
    ((TrivSqZeroExt.fstHom ℚ (DualNumber ℚ) (DualNumber ℚ)).comp
      ((TrivSqZeroExt.fstHom ℚ (DualNumber (DualNumber ℚ))
        (DualNumber (DualNumber ℚ))).comp
        (TrivSqZeroExt.fstHom ℚ (DualNumber (DualNumber (DualNumber ℚ)))
          (DualNumber (DualNumber (DualNumber ℚ))))))

theorem residue_polyToC16 (p : P) : residueC16 (polyToC16 p) = origin p := by
  have h : residueC16.comp polyToC16 =
      (MvPolynomial.aeval (fun _ : Fin 4 => (0 : ℚ)) : P →ₐ[ℚ] ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [polyToC16, residueC16, cx, cy, cz, cw]
  exact AlgHom.congr_fun h p

theorem c16_isUnit_iff (c : C16) : IsUnit c ↔ residueC16 c ≠ 0 := by
  change IsUnit c ↔ c.fst.fst.fst.fst ≠ 0
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

theorem polyToC16_denominator_isUnit (s : originIdeal.primeCompl) :
    IsUnit (polyToC16 s) := by
  apply (c16_isUnit_iff _).mpr
  rw [residue_polyToC16]
  exact s.property

/-- Extension to the actual localization at the common origin. -/
def sourceToC16 : R →ₐ[ℚ] C16 :=
  IsLocalization.liftAlgHom (S := R) (M := originIdeal.primeCompl)
    (f := polyToC16) polyToC16_denominator_isUnit

@[simp] theorem sourceToC16_algebraMap (p : P) :
    sourceToC16 (algebraMap P R p) = polyToC16 p :=
  IsLocalization.lift_eq polyToC16_denominator_isUnit p

def localQ16 : Ideal R := q16Ideal.map (algebraMap P R)
abbrev localQuotient16 := R ⧸ localQ16

theorem sourceToC16_surjective : Function.Surjective sourceToC16 := by
  intro c
  obtain ⟨p, hp⟩ := polyToC16_surjective c
  exact ⟨algebraMap P R p, (sourceToC16_algebraMap p).trans hp⟩

theorem sourceToC16_ker : RingHom.ker sourceToC16 = localQ16 := by
  apply le_antisymm
  · intro r hr
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq originIdeal.primeCompl r
    change sourceToC16 (IsLocalization.mk' R p s) = 0 at hr
    have hp : polyToC16 p = 0 := by
      have h := congrArg sourceToC16 (IsLocalization.mk'_spec R p s)
      rw [map_mul, sourceToC16_algebraMap, sourceToC16_algebraMap, hr, zero_mul] at h
      exact h.symm
    have hpI : p ∈ q16Ideal := by
      rw [← polyToC16_ker]
      exact hp
    exact (IsLocalization.mem_map_algebraMap_iff originIdeal.primeCompl R).mpr
      ⟨⟨⟨p, hpI⟩, s⟩, IsLocalization.mk'_spec R p s⟩
  · change q16Ideal.map (algebraMap P R) ≤ RingHom.ker sourceToC16
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change sourceToC16 (algebraMap P R p) = 0
    rw [sourceToC16_algebraMap]
    exact q16Ideal_le_ker hp

/-- No completion or numerical normal-form assumption is used here. -/
def localQuotientEquiv16 : localQuotient16 ≃ₐ[ℚ] C16 :=
  (Ideal.quotientEquivAlgOfEq ℚ sourceToC16_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective sourceToC16_surjective)

@[simp] theorem localQuotientEquiv16_mk (r : R) :
    localQuotientEquiv16 (Ideal.Quotient.mk localQ16 r) = sourceToC16 r := by
  simp [localQuotientEquiv16]

/-- The finite commutative model has the actual local source's module action. -/
instance c16AlgebraP : Algebra P C16 := polyToC16.toRingHom.toAlgebra
instance c16AlgebraR : Algebra R C16 := sourceToC16.toRingHom.toAlgebra

instance c16ScalarTowerQP : IsScalarTower ℚ P C16 :=
  IsScalarTower.of_algebraMap_eq fun a => (polyToC16.commutes a).symm

instance c16ScalarTowerQR : IsScalarTower ℚ R C16 :=
  IsScalarTower.of_algebraMap_eq fun a => (sourceToC16.commutes a).symm

instance c16ScalarTowerPR : IsScalarTower P R C16 :=
  IsScalarTower.of_algebraMap_eq fun p => (sourceToC16_algebraMap p).symm

/-- In particular the equivalence is linear for the original local source,
not merely a coefficient-field equivalence of vector spaces. -/
def localQuotientEquiv16_R : localQuotient16 ≃ₐ[R] C16 :=
  { localQuotientEquiv16.toRingEquiv with
    commutes' := localQuotientEquiv16_mk }

@[simp] theorem c16_source_x : algebraMap R C16 (algebraMap P R x) = cx := by
  exact (sourceToC16_algebraMap x).trans polyToC16_x

@[simp] theorem c16_source_y : algebraMap R C16 (algebraMap P R y) = cy := by
  exact (sourceToC16_algebraMap y).trans polyToC16_y

@[simp] theorem c16_source_z : algebraMap R C16 (algebraMap P R z) = cz := by
  exact (sourceToC16_algebraMap z).trans polyToC16_z

@[simp] theorem c16_source_w : algebraMap R C16 (algebraMap P R w) = cw := by
  exact (sourceToC16_algebraMap w).trans polyToC16_w

end Gerstenhaber.LocalTorCounterexample
