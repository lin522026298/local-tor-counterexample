module

public import Gerstenhaber.LocalTorCounterexample.ActualQuotient16
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.KrullDimension.Zero

/-!
The actual common-origin local source has residue field exactly ℚ.
Consequently compatible finite-dimensional ℚ-modules have the same local
module length and ℚ-dimension. No residue-degree or support assumption is
inserted as an input to the counterexample.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample

open IsLocalRing Model16

local instance (priority := 2000) : Semiring C16 := commRingC16.toSemiring
local instance (priority := 2000) : Monoid C16 := commRingC16.toMonoid
local instance (priority := 2000) : Mul C16 := commRingC16.toMul
local instance (priority := 2000) : Algebra ℚ C16 := TrivSqZeroExt.algebra' ℚ D3 D3

/-- The actual localization's residue evaluation, via the already proved quotient map. -/
def sourceToRat : R →ₐ[ℚ] ℚ := residueC16.comp sourceToC16

theorem sourceToRat_surjective : Function.Surjective sourceToRat := by
  intro a
  refine ⟨algebraMap ℚ R a, ?_⟩
  simp

instance sourceToRat_isLocalHom : IsLocalHom sourceToRat.toRingHom :=
  IsLocalHom.of_surjective sourceToRat.toRingHom sourceToRat_surjective

def sourceResidueToRat : ResidueField R →ₐ[ℚ] ℚ where
  __ := ResidueField.lift sourceToRat.toRingHom
  commutes' a := by
    change sourceToRat (algebraMap ℚ R a) = algebraMap ℚ ℚ a
    exact sourceToRat.commutes a

/-- This identifies the actual residue field, including its coefficient-field structure. -/
def sourceResidueFieldEquiv : ResidueField R ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofBijective sourceResidueToRat
    ⟨sourceResidueToRat.toRingHom.injective, fun a =>
      ⟨algebraMap ℚ (ResidueField R) a, by simp⟩⟩

theorem source_residue_coefficient_surjective :
    Function.Surjective (algebraMap ℚ (ResidueField R)) := by
  intro a
  refine ⟨sourceResidueFieldEquiv a, ?_⟩
  exact (sourceResidueFieldEquiv.symm.commutes _).symm.trans
    (sourceResidueFieldEquiv.symm_apply_apply a)

theorem source_residue_extension_surjective :
    Function.Surjective (algebraMap (ResidueField ℚ) (ResidueField R)) := by
  intro a
  obtain ⟨q, hq⟩ := source_residue_coefficient_surjective a
  refine ⟨algebraMap ℚ (ResidueField ℚ) q, ?_⟩
  simpa only [← IsScalarTower.algebraMap_apply] using hq

/-- The residue degree appearing in local length restriction is proved to be one. -/
theorem source_residue_length : Module.length (ResidueField ℚ) (ResidueField R) = 1 := by
  calc
    _ = Module.length (ResidueField R) (ResidueField R) :=
      Module.length_eq_of_surjective (M := ResidueField R) source_residue_extension_surjective
    _ = 1 := by simp

theorem source_length_eq_rat_length (M : Type*) [AddCommGroup M]
    [Module ℚ M] [Module R M] [IsScalarTower ℚ R M] :
    Module.length R M = Module.length ℚ M := by
  simpa only [source_residue_length, mul_one] using
    (IsLocalRing.length_restrictScalars ℚ R M).symm

/-- The finite-dimensional hypothesis is exactly the coefficient-vector-space fact
needed by the rank certificates. Local support and residue degree are not extra inputs. -/
theorem source_length_eq_finrank (M : Type*) [AddCommGroup M]
    [Module ℚ M] [Module R M] [IsScalarTower ℚ R M] [Module.Finite ℚ M] :
    Module.length R M = Module.finrank ℚ M := by
  rw [source_length_eq_rat_length M, Module.length_eq_finrank]

theorem source_isFiniteLength (M : Type*) [AddCommGroup M]
    [Module ℚ M] [Module R M] [IsScalarTower ℚ R M] [Module.Finite ℚ M] :
    IsFiniteLength R M := by
  apply Module.length_ne_top_iff.mp
  rw [source_length_eq_finrank M]
  simp

instance finite_rat_D1 : Module.Finite ℚ D1 := by
  change Module.Finite ℚ (ℚ × ℚ)
  infer_instance

instance finite_rat_D2 : Module.Finite ℚ D2 := by
  change Module.Finite ℚ (D1 × D1)
  infer_instance

instance finite_rat_D3 : Module.Finite ℚ D3 := by
  change Module.Finite ℚ (D2 × D2)
  infer_instance

instance finite_rat_C16 : Module.Finite ℚ C16 := by
  change Module.Finite ℚ (D3 × D3)
  infer_instance

theorem c16_length_eq_finrank : Module.length R C16 = Module.finrank ℚ C16 :=
  source_length_eq_finrank C16

theorem c16_quotient_length_eq_finrank (I : Ideal C16) :
    Module.length R (C16 ⧸ I) = Module.finrank ℚ (C16 ⧸ I) :=
  source_length_eq_finrank (C16 ⧸ I)

instance finite_rat_localQuotient16 : Module.Finite ℚ localQuotient16 :=
  Module.Finite.equiv localQuotientEquiv16.toLinearEquiv.symm

theorem localQuotient16_length_eq_finrank :
    Module.length R localQuotient16 = Module.finrank ℚ localQuotient16 :=
  source_length_eq_finrank localQuotient16

/-- The actual four-square quotient is local Artinian, so its kernel is m-primary. -/
theorem localQ16_radical : localQ16.radical = maximalIdeal R := by
  have : IsLocalRing C16 :=
    IsLocalRing.of_surjective' sourceToC16.toRingHom sourceToC16_surjective
  have : IsArtinianRing C16 :=
    isArtinian_of_tower ℚ (inferInstanceAs (IsArtinian ℚ C16))
  have : Ring.KrullDimLE 0 C16 := Ring.KrullDimLE.mk₀ fun I hI =>
    (IsArtinianRing.isPrime_iff_isMaximal I).mp hI
  have : IsLocalHom sourceToC16.toRingHom :=
    IsLocalHom.of_surjective sourceToC16.toRingHom sourceToC16_surjective
  rw [← sourceToC16_ker, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical]
  rw [show (⊥ : Ideal C16).radical = maximalIdeal C16 from
    Ring.KrullDimLE.nilradical_eq_maximalIdeal C16]
  exact IsLocalRing.maximalIdeal_comap sourceToC16.toRingHom

theorem localQ16_isPrimary : localQ16.IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical (localQ16_radical ▸ inferInstance)

theorem localQ16_ne_top : localQ16 ≠ ⊤ := by
  intro h
  have hr := localQ16_radical
  rw [h, Ideal.radical_top] at hr
  exact (maximalIdeal.isMaximal R).ne_top hr.symm

/-- Over this local source every proper ideal still has a proper m-primary sum
with the actual four-square parameter ideal. -/
theorem proper_sup_localQ16 (I : Ideal R) (hI : I ≠ ⊤) :
    (I ⊔ localQ16) ≠ ⊤ ∧ (I ⊔ localQ16).radical = maximalIdeal R := by
  have hIm : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have hQm : localQ16 ≤ maximalIdeal R :=
    (Ideal.le_radical : localQ16 ≤ localQ16.radical).trans_eq localQ16_radical
  have hsum : I ⊔ localQ16 ≤ maximalIdeal R := sup_le hIm hQm
  refine ⟨ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hsum, ?_⟩
  apply le_antisymm
  · have hmPrime : (maximalIdeal R).IsPrime := inferInstance
    exact hmPrime.radical_le_iff.mpr hsum
  · rw [← localQ16_radical]
    exact Ideal.radical_mono le_sup_right

theorem proper_sup_localQ16_isPrimary (I : Ideal R) (hI : I ≠ ⊤) :
    (I ⊔ localQ16).IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical ((proper_sup_localQ16 I hI).2 ▸ inferInstance)

theorem regularSequence_sup_localQ16_proper (rs : List R)
    (h : RingTheory.Sequence.IsRegular R rs) :
    (Ideal.ofList rs ⊔ localQ16) ≠ ⊤ ∧
      (Ideal.ofList rs ⊔ localQ16).radical = maximalIdeal R := by
  apply proper_sup_localQ16
  intro ht
  apply h.top_ne_smul
  change (⊤ : Ideal R) = Ideal.ofList rs * ⊤
  rw [ht, Ideal.mul_top]

end Gerstenhaber.LocalTorCounterexample
