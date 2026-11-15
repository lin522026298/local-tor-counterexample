module

public import Gerstenhaber.LocalTorCounterexample.ActualQuotient16
public import Gerstenhaber.LocalTorCounterexample.ActualRanks16
public import Gerstenhaber.LocalTorCounterexample.CommonQuotient16
public import Gerstenhaber.LocalTorCounterexample.HomogeneousRegularSource
public import Gerstenhaber.LocalTorCounterexample.KoszulResolution
public import Gerstenhaber.LocalTorCounterexample.KoszulResolutionDimensions
public import Gerstenhaber.LocalTorCounterexample.LengthBridge16

/-! A concrete homogeneous local Tor-length counterexample, with the actual
local-ring quotients and their derived tensor and composition lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace Gerstenhaber.LocalTorCounterexample.Counterexample16

open Model16 Gerstenhaber.CanonicalSyzygy
open RingTheory.Sequence
open CategoryTheory
open scoped ModuleCat.Algebra

def r1 : R := algebraMap P R g16_1
def r2 : R := algebraMap P R g16_2
def r3 : R := algebraMap P R g16_3

theorem actual_regular : IsRegular R [r1,r2,r3] := by
  simpa only [r1,r2,r3,localG16,G16,List.map_cons,List.map_nil]
    using localG16_isRegular

theorem r1_image : algebraMap R C16 r1=v := by
  simp only [r1,g16_1,map_add,map_pow,map_mul,c16_source_x,c16_source_z,
    cx_sq,zero_add,v]

theorem r2_image : algebraMap R C16 r2=t := by
  simp only [r2,g16_2,map_add,map_pow,map_mul,c16_source_y,c16_source_w,
    cw_sq,zero_add,t]

theorem r3_image : algebraMap R C16 r3=u := by
  simp only [r3,g16_3,map_add,map_pow,map_mul,c16_source_x,c16_source_y,
    c16_source_z,c16_source_w,cy_sq,cz_sq,zero_add,u]

theorem actual_d1_eq :
    (moduleD1 (R:=R) C16 r1 r2 r3).restrictScalars ℚ =
    (moduleD1 (R:=C16) C16 v t u).restrictScalars ℚ := by
  apply LinearMap.ext
  intro q
  change r1 • q.1+(r2 • q.2.1+r3 • q.2.2) =
    v*q.1+(t*q.2.1+u*q.2.2)
  simp only [Algebra.smul_def,r1_image,r2_image,r3_image]

theorem actual_d2_eq :
    (moduleD2 (R:=R) C16 r1 r2 r3).restrictScalars ℚ =
    (moduleD2 (R:=C16) C16 v t u).restrictScalars ℚ := by
  apply LinearMap.ext
  intro q
  change (-(r2 • q.1)-r3 • q.2.1, r1 • q.1-r3 • q.2.2,
      r1 • q.2.1+r2 • q.2.2) =
    (-(t*q.1)-u*q.2.1, v*q.1-u*q.2.2, v*q.2.1+t*q.2.2)
  simp only [Algebra.smul_def,r1_image,r2_image,r3_image]

theorem actual_d3_eq :
    (moduleD3 (R:=R) C16 r1 r2 r3).restrictScalars ℚ =
    (moduleD3 (R:=C16) C16 v t u).restrictScalars ℚ := by
  apply LinearMap.ext
  intro q
  change (r3 • q,-(r2 • q),r1 • q) = (u*q,-(t*q),v*q)
  simp only [Algebra.smul_def,r1_image,r2_image,r3_image]

def I16 : Ideal R := tripleIdeal r1 r2 r3
def J16 : Ideal R := localQ16

theorem I16_eq_localG : I16=Ideal.ofList localG16 := rfl

theorem J16_eq_localQSequence : J16=Ideal.ofList localQ16Sequence := by
  change (Ideal.ofList Q16).map (algebraMap P R)=
    Ideal.ofList (Q16.map (algebraMap P R))
  rw [Ideal.ofList,Ideal.map_span]
  congr 1
  ext a
  simp

theorem ambient_regular_local : IsRegularLocalRing R := inferInstance
theorem ambient_dimension : ringKrullDim R=4 := source_ringKrullDim

theorem I16_regular_triple :
    ∃ rs : List R, rs.length=3 ∧ IsRegular R rs ∧ Ideal.ofList rs=I16 :=
  ⟨[r1,r2,r3],rfl,actual_regular,rfl⟩

theorem J16_regular_quadruple :
    ∃ rs : List R, rs.length=4 ∧ IsRegular R rs ∧ Ideal.ofList rs=J16 := by
  refine ⟨localQ16Sequence,?_,localQ16Sequence_isRegular,J16_eq_localQSequence.symm⟩
  rfl

theorem common_m_primary :
    (I16 ⊔ J16) ≠ ⊤ ∧ (I16 ⊔ J16).radical=IsLocalRing.maximalIdeal R := by
  exact regularSequence_sup_localQ16_proper [r1,r2,r3] actual_regular

theorem common_isPrimary : (I16 ⊔ J16).IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical
    (common_m_primary.2 ▸ inferInstance)

abbrev actualIQuotient := quotient r1 r2 r3

/-- Both arguments here are literal quotients of the original local source. -/
abbrev actualTorOne : ModuleCat R :=
  TorFirst (ModuleCat.of R actualIQuotient) (ModuleCat.of R localQuotient16) 1

abbrev modelTorOne : ModuleCat R :=
  TorFirst (ModuleCat.of R actualIQuotient) (ModuleCat.of R C16) 1

/-- Replacing the second quotient by its PROVED actual algebra model. -/
def actualTorOneIsoModel : actualTorOne ≅ modelTorOne :=
  ((CategoryTheory.Tor' (ModuleCat R) 1).obj (ModuleCat.of R actualIQuotient)).mapIso
    localQuotientEquiv16_R.toLinearEquiv.toModuleIso

theorem actual_d1_rank : Module.finrank ℚ
    (LinearMap.range ((moduleD1 (R:=R) C16 r1 r2 r3).restrictScalars ℚ))=8 := by
  rw [actual_d1_eq]
  exact ActualRanks16.D1_rank

theorem actual_d2_rank : Module.finrank ℚ
    (LinearMap.range ((moduleD2 (R:=R) C16 r1 r2 r3).restrictScalars ℚ))=18 := by
  rw [actual_d2_eq]
  exact ActualRanks16.D2_rank

theorem actual_d3_rank : Module.finrank ℚ
    (LinearMap.range ((moduleD3 (R:=R) C16 r1 r2 r3).restrictScalars ℚ))=8 := by
  rw [actual_d3_eq]
  exact ActualRanks16.D3_rank

theorem modelTorOne_finrank : Module.finrank ℚ modelTorOne=22 := by
  change Module.finrank ℚ
    (TorFirst (ModuleCat.of R (quotient r1 r2 r3)) (ModuleCat.of R C16) 1)=22
  rw [torFirstOne_finrank C16 ℚ r1 r2 r3 actual_regular,
    finrank_C16,actual_d1_rank,actual_d2_rank]

theorem actualTorOne_finrank : Module.finrank ℚ actualTorOne=22 := by
  rw [(actualTorOneIsoModel.toLinearEquiv.restrictScalars ℚ).finrank_eq]
  exact modelTorOne_finrank

instance actualTorOne_finite_rat : Module.Finite ℚ actualTorOne :=
  Module.finite_of_finrank_pos (by rw [actualTorOne_finrank]; decide)

theorem actualTorOne_length : Module.length R actualTorOne=22 := by
  rw [source_length_eq_finrank actualTorOne,actualTorOne_finrank]
  norm_num

theorem commonQuotient_finrank_eight : Module.finrank ℚ commonQuotient16=8 := by
  rw [commonQuotient16_finrank,finrank_C16]
  change 16-Module.finrank ℚ (LinearMap.range ActualRanks16.D1)=8
  rw [ActualRanks16.D1_rank]

instance commonQuotient_finite_rat : Module.Finite ℚ commonQuotient16 :=
  Module.finite_of_finrank_pos (by rw [commonQuotient_finrank_eight]; decide)

theorem commonQuotient_length_eight : Module.length R commonQuotient16=8 := by
  rw [source_length_eq_finrank commonQuotient16,commonQuotient_finrank_eight]
  norm_num

/-- The strict defect is in the ACTUAL derived tensor of the two original
local-ring quotients, measured by composition length over that same ring. -/
theorem actualTorOne_lt_three_common :
    Module.length R actualTorOne < 3*Module.length R (R ⧸ (I16 ⊔ J16)) := by
  change Module.length R actualTorOne < 3*Module.length R commonQuotient16
  rw [actualTorOne_length,commonQuotient_length_eight]
  norm_num

/-- A single concrete statement includes every local-ring/regular-sequence
source condition and the strict ACTUAL Tor composition-length defect.
`TorFirst` is mathlib's first-variable left-derived tensor, as used by
the cited regular-sequence resolution calculation. -/
theorem actual_local_tor_counterexample :
    IsRegularLocalRing R ∧ ringKrullDim R=4 ∧
    (∃ rs : List R, rs.length=3 ∧ IsRegular R rs ∧ Ideal.ofList rs=I16) ∧
    (∃ rs : List R, rs.length=4 ∧ IsRegular R rs ∧ Ideal.ofList rs=J16) ∧
    (I16 ⊔ J16) ≠ ⊤ ∧ (I16 ⊔ J16).radical=IsLocalRing.maximalIdeal R ∧
    Module.length R (R ⧸ (I16 ⊔ J16))=8 ∧
    Module.length R
      (TorFirst (ModuleCat.of R (R ⧸ I16)) (ModuleCat.of R (R ⧸ J16)) 1)=22 ∧
    Module.length R
      (TorFirst (ModuleCat.of R (R ⧸ I16)) (ModuleCat.of R (R ⧸ J16)) 1) <
        3*Module.length R (R ⧸ (I16 ⊔ J16)) := by
  refine ⟨ambient_regular_local,ambient_dimension,I16_regular_triple,
    J16_regular_quadruple,common_m_primary.1,common_m_primary.2,?_,?_,?_⟩
  · exact commonQuotient_length_eight
  · exact actualTorOne_length
  · exact actualTorOne_lt_three_common

/-- The conjectured first Tor length lower bound, restricted only to
the concrete four-dimensional regular local ring constructed here. -/
def LocalTorOneLowerBound : Prop :=
  ∀ I J : Ideal R,
    (∃ rs : List R, rs.length=3 ∧ IsRegular R rs ∧ Ideal.ofList rs=I) →
    (∃ rs : List R, rs.length=4 ∧ IsRegular R rs ∧ Ideal.ofList rs=J) →
    (I ⊔ J) ≠ ⊤ → (I ⊔ J).radical=IsLocalRing.maximalIdeal R →
    3*Module.length R (R ⧸ (I ⊔ J)) ≤
      Module.length R
        (TorFirst (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ J)) 1)

theorem local_tor_one_lower_bound_false : ¬LocalTorOneLowerBound := by
  intro h
  have hle := h I16 J16 I16_regular_triple J16_regular_quadruple
    common_m_primary.1 common_m_primary.2
  exact (not_le_of_gt actualTorOne_lt_three_common) hle

/-- Genuine derived tensor of literal quotients, in every degree. -/
abbrev actualTor (n : ℕ) : ModuleCat R :=
  TorFirst (ModuleCat.of R (R ⧸ I16)) (ModuleCat.of R (R ⧸ J16)) n

abbrev modelTor (n : ℕ) : ModuleCat R :=
  TorFirst (ModuleCat.of R (R ⧸ I16)) (ModuleCat.of R C16) n

def actualTorIsoModel (n : ℕ) : actualTor n ≅ modelTor n :=
  ((CategoryTheory.Tor' (ModuleCat R) n).obj (ModuleCat.of R (R ⧸ I16))).mapIso
    localQuotientEquiv16_R.toLinearEquiv.toModuleIso

instance actualTor_finite_rat (n : ℕ) : Module.Finite ℚ (actualTor n) := by
  let : Module.Finite ℚ (modelTor n) :=
    torFirst_finite C16 ℚ r1 r2 r3 actual_regular n
  exact Module.Finite.equiv
    ((actualTorIsoModel n).toLinearEquiv.restrictScalars ℚ).symm

theorem actualTor_finrank_zero : Module.finrank ℚ (actualTor 0)=8 := by
  rw [((actualTorIsoModel 0).toLinearEquiv.restrictScalars ℚ).finrank_eq]
  change Module.finrank ℚ
    (TorFirst (ModuleCat.of R (quotient r1 r2 r3)) (ModuleCat.of R C16) 0)=8
  rw [torFirstZero_finrank C16 ℚ r1 r2 r3 actual_regular,finrank_C16,actual_d1_rank]

theorem actualTor_finrank_one : Module.finrank ℚ (actualTor 1)=22 :=
  actualTorOne_finrank

theorem actualTor_finrank_two : Module.finrank ℚ (actualTor 2)=22 := by
  rw [((actualTorIsoModel 2).toLinearEquiv.restrictScalars ℚ).finrank_eq]
  change Module.finrank ℚ
    (TorFirst (ModuleCat.of R (quotient r1 r2 r3)) (ModuleCat.of R C16) 2)=22
  rw [torFirstTwo_finrank C16 ℚ r1 r2 r3 actual_regular,
    finrank_C16,actual_d2_rank,actual_d3_rank]

theorem actualTor_finrank_three : Module.finrank ℚ (actualTor 3)=8 := by
  rw [((actualTorIsoModel 3).toLinearEquiv.restrictScalars ℚ).finrank_eq]
  change Module.finrank ℚ
    (TorFirst (ModuleCat.of R (quotient r1 r2 r3)) (ModuleCat.of R C16) 3)=8
  rw [torFirstThree_finrank C16 ℚ r1 r2 r3 actual_regular,finrank_C16,actual_d3_rank]

theorem actualTor_finrank_high (n : ℕ) : Module.finrank ℚ (actualTor (n+4))=0 := by
  rw [((actualTorIsoModel (n+4)).toLinearEquiv.restrictScalars ℚ).finrank_eq]
  exact torFirst_high_finrank C16 ℚ r1 r2 r3 actual_regular n

theorem actualTor_length_zero : Module.length R (actualTor 0)=8 := by
  rw [source_length_eq_finrank (actualTor 0),actualTor_finrank_zero]
  norm_num

theorem actualTor_length_one : Module.length R (actualTor 1)=22 :=
  actualTorOne_length

theorem actualTor_length_two : Module.length R (actualTor 2)=22 := by
  rw [source_length_eq_finrank (actualTor 2),actualTor_finrank_two]
  norm_num

theorem actualTor_length_three : Module.length R (actualTor 3)=8 := by
  rw [source_length_eq_finrank (actualTor 3),actualTor_finrank_three]
  norm_num

theorem actualTor_length_high (n : ℕ) : Module.length R (actualTor (n+4))=0 := by
  rw [source_length_eq_finrank (actualTor (n+4)),actualTor_finrank_high]
  norm_num

theorem actualTor_length_four : Module.length R (actualTor 4)=0 :=
  actualTor_length_high 0

/-- Complete composition-length table in the original local source. -/
theorem actualTor_length_table :
    (Module.length R (actualTor 0),Module.length R (actualTor 1),
      Module.length R (actualTor 2),Module.length R (actualTor 3),
      Module.length R (actualTor 4))=(8,22,22,8,0) := by
  rw [actualTor_length_zero,actualTor_length_one,actualTor_length_two,
    actualTor_length_three,actualTor_length_four]

theorem actualTor_total_length :
    (∑ i ∈ Finset.range 5,Module.length R (actualTor i))=60 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,
    actualTor_length_zero,actualTor_length_one,actualTor_length_two,
    actualTor_length_three,actualTor_length_four]
  norm_num

/-- This is the actual n=4, k=3 total-length defect, not an inference
from just the first homology or an assumed self-duality. -/
theorem actualTor_total_lt_bound :
    (∑ i ∈ Finset.range 5,Module.length R (actualTor i)) <
      2^3*Module.length R (R ⧸ (I16 ⊔ J16)) := by
  change (∑ i ∈ Finset.range 5,Module.length R (actualTor i)) <
    2^3*Module.length R commonQuotient16
  rw [actualTor_total_length,commonQuotient_length_eight]
  norm_num

def LocalTorTotalLowerBound : Prop :=
  ∀ I J : Ideal R,
    (∃ rs : List R, rs.length=3 ∧ IsRegular R rs ∧ Ideal.ofList rs=I) →
    (∃ rs : List R, rs.length=4 ∧ IsRegular R rs ∧ Ideal.ofList rs=J) →
    (I ⊔ J) ≠ ⊤ → (I ⊔ J).radical=IsLocalRing.maximalIdeal R →
    2^3*Module.length R (R ⧸ (I ⊔ J)) ≤
      ∑ i ∈ Finset.range 5,Module.length R
        (TorFirst (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ J)) i)

theorem local_tor_total_lower_bound_false : ¬LocalTorTotalLowerBound := by
  intro h
  have hle := h I16 J16 I16_regular_triple J16_regular_quadruple
    common_m_primary.1 common_m_primary.2
  exact (not_le_of_gt actualTor_total_lt_bound) hle

end Gerstenhaber.LocalTorCounterexample.Counterexample16
