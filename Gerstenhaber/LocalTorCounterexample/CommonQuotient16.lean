module

public import Gerstenhaber.LocalTorCounterexample.ActualQuotient16
public import Gerstenhaber.LocalTorCounterexample.HomogeneousRegularSource
public import Gerstenhaber.LocalTorCounterexample.KoszulResolution

/-!
The common quotient of the two actual source ideals is identified with the
quotient by the actual three multiplication images in the commutative model.
This supplies the common-colength term independently of the Tor computation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample

open Model16

@[simp] theorem polyToC16_g16_1 : polyToC16 g16_1 = v := by
  simp [g16_1, v, cx_sq]

@[simp] theorem polyToC16_g16_2 : polyToC16 g16_2 = t := by
  simp [g16_2, t, cw_sq]

@[simp] theorem polyToC16_g16_3 : polyToC16 g16_3 = u := by
  simp [g16_3, u, cy_sq, cz_sq]

@[simp] theorem source_g16_1 : algebraMap R C16 (algebraMap P R g16_1) = v := by
  exact (sourceToC16_algebraMap g16_1).trans polyToC16_g16_1

@[simp] theorem source_g16_2 : algebraMap R C16 (algebraMap P R g16_2) = t := by
  exact (sourceToC16_algebraMap g16_2).trans polyToC16_g16_2

@[simp] theorem source_g16_3 : algebraMap R C16 (algebraMap P R g16_3) = u := by
  exact (sourceToC16_algebraMap g16_3).trans polyToC16_g16_3

def modelCommonIdeal16 : Ideal C16 := Ideal.ofList [v, t, u]

theorem sourceToC16_map_localG16 :
    (Ideal.ofList localG16).map sourceToC16.toRingHom = modelCommonIdeal16 := by
  rw [Ideal.map_ofList]
  simp [localG16, G16, modelCommonIdeal16]

abbrev commonQuotient16 := R ⧸ (Ideal.ofList localG16 ⊔ localQ16)

def commonSourceToC16 : R →ₐ[ℚ] (C16 ⧸ modelCommonIdeal16) :=
  (Ideal.Quotient.mkₐ ℚ modelCommonIdeal16).comp sourceToC16

theorem commonSourceToC16_surjective : Function.Surjective commonSourceToC16 :=
  Ideal.Quotient.mk_surjective.comp sourceToC16_surjective

theorem commonSourceToC16_ker :
    RingHom.ker commonSourceToC16 = Ideal.ofList localG16 ⊔ localQ16 := by
  change RingHom.ker ((Ideal.Quotient.mk modelCommonIdeal16).comp
    sourceToC16.toRingHom) = _
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← sourceToC16_map_localG16,
    Ideal.comap_map_of_surjective' sourceToC16.toRingHom sourceToC16_surjective]
  exact congrArg (fun I : Ideal R => Ideal.ofList localG16 ⊔ I) sourceToC16_ker

/-- The common quotient in the original regular local ring, as an actual algebra. -/
def commonQuotientEquiv16 : commonQuotient16 ≃ₐ[ℚ] C16 ⧸ modelCommonIdeal16 :=
  (Ideal.quotientEquivAlgOfEq ℚ commonSourceToC16_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective commonSourceToC16_surjective)

@[simp] theorem commonQuotientEquiv16_mk (r : R) :
    commonQuotientEquiv16 (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk modelCommonIdeal16 (sourceToC16 r) := by
  simp [commonQuotientEquiv16, commonSourceToC16]

def commonQuotientEquiv16_R : commonQuotient16 ≃ₐ[R] C16 ⧸ modelCommonIdeal16 :=
  { commonQuotientEquiv16.toRingEquiv with
    commutes' := commonQuotientEquiv16_mk }

/-- The literal coefficient-field map `(p,q,r) ↦ v*p + t*q + u*r`. -/
abbrev modelCommonD1 : CanonicalSyzygy.KoszulTriple C16 →ₗ[ℚ] C16 :=
  (d1 v t u).restrictScalars ℚ

@[simp] theorem modelCommonD1_apply (p : CanonicalSyzygy.KoszulTriple C16) :
    modelCommonD1 p = v * p.1 + (t * p.2.1 + u * p.2.2) := rfl

theorem modelCommonD1_range :
    LinearMap.range modelCommonD1 = modelCommonIdeal16.restrictScalars ℚ := by
  rw [LinearMap.range_restrictScalars, d1_range]
  rfl

/-- This is the quotient by the image of the actual multiplication map,
with no substitution of an expected numerical cokernel dimension. -/
def commonQuotientCokerEquiv16 :
    commonQuotient16 ≃ₗ[ℚ] C16 ⧸ LinearMap.range modelCommonD1 :=
  commonQuotientEquiv16.toLinearEquiv.trans
    ((Submodule.Quotient.restrictScalarsEquiv ℚ modelCommonIdeal16).symm.trans
      (Submodule.quotEquivOfEq _ _ modelCommonD1_range.symm))

/-- The exact common-colength formula; the matrix layer supplies the actual rank. -/
theorem commonQuotient16_finrank :
    Module.finrank ℚ commonQuotient16 =
      Module.finrank ℚ C16 - Module.finrank ℚ (LinearMap.range modelCommonD1) := by
  have : Module.Finite ℚ D1 := by
    change Module.Finite ℚ (ℚ × ℚ)
    infer_instance
  have : Module.Finite ℚ D2 := by
    change Module.Finite ℚ (D1 × D1)
    infer_instance
  have : Module.Finite ℚ D3 := by
    change Module.Finite ℚ (D2 × D2)
    infer_instance
  have : Module.Finite ℚ C16 := by
    change Module.Finite ℚ (D3 × D3)
    infer_instance
  rw [commonQuotientCokerEquiv16.finrank_eq]
  exact Submodule.finrank_quotient _

end Gerstenhaber.LocalTorCounterexample
