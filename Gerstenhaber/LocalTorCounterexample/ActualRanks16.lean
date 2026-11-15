module

public import Gerstenhaber.LocalTorCounterexample.Model16
public import Gerstenhaber.LocalTorCounterexample.FiniteKoszul16
public import Gerstenhaber.LocalTorCounterexample.KoszulResolution
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The finite certificates are the ranks of actual coefficient differentials
on the commutative ring C16, in residue order (v,t,u). -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample.ActualRanks16

open Model16 Gerstenhaber.CanonicalSyzygy
open scoped Matrix
attribute [local simp] Matrix.of_apply

abbrev S := I ⊕ (I ⊕ I)
abbrev Triple := KoszulTriple C16

def tripleIndex : S ≃ Fin 48 :=
  (Equiv.sumCongr (Equiv.refl I) (finSumFinEquiv : I ⊕ I ≃ Fin 32)).trans
    (finSumFinEquiv : I ⊕ Fin 32 ≃ Fin 48)

def tripleBasis : Module.Basis S ℚ Triple := basis.prod (basis.prod basis)

def D1 : Triple →ₗ[ℚ] C16 := (moduleD1 (R := C16) C16 v t u).restrictScalars ℚ
def D2 : Triple →ₗ[ℚ] Triple := (moduleD2 (R := C16) C16 v t u).restrictScalars ℚ
def D3 : C16 →ₗ[ℚ] Triple := (moduleD3 (R := C16) C16 v t u).restrictScalars ℚ

def reverseSign : Triple ≃ₗ[ℚ] Triple :=
  (reverseSignEquiv (R := C16) C16).restrictScalars ℚ

def middleMap : Triple →ₗ[ℚ] Triple := reverseSign.toLinearMap.comp D2
def stackMap : C16 →ₗ[ℚ] Triple := reverseSign.toLinearMap.comp D3

theorem D1_apply (z : Triple) : D1 z = v*z.1 + (t*z.2.1 + u*z.2.2) := rfl

theorem middleMap_apply (z : Triple) : middleMap z =
    (v*z.2.1 + t*z.2.2, -v*z.1 + u*z.2.2, -t*z.1-u*z.2.1) := by
  exact reverseSign_moduleD2 C16 v t u z

theorem stackMap_apply (a : C16) : stackMap a = (v*a,t*a,u*a) :=
  reverseSign_moduleD3 C16 v t u a

def row3 {R : Type*} (A B C : Matrix I I R) : Matrix I S R :=
  fun i j => match j with
  | Sum.inl j => A i j
  | Sum.inr (Sum.inl j) => B i j
  | Sum.inr (Sum.inr j) => C i j

def col3 {R : Type*} (A B C : Matrix I I R) : Matrix S I R :=
  fun i j => match i with
  | Sum.inl i => A i j
  | Sum.inr (Sum.inl i) => B i j
  | Sum.inr (Sum.inr i) => C i j

def skew3 {R : Type*} [Zero R] [Neg R] (A B C : Matrix I I R) : Matrix S S R :=
  fun i j => match i, j with
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl i, Sum.inr (Sum.inl j) => A i j
  | Sum.inl i, Sum.inr (Sum.inr j) => B i j
  | Sum.inr (Sum.inl i), Sum.inl j => -A i j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => C i j
  | Sum.inr (Sum.inr i), Sum.inl j => -B i j
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => -C i j
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 0

theorem d1_blocks_Int : row3 VInt TInt UInt =
    FiniteData16.d1Int.submatrix (Equiv.refl I) tripleIndex := by decide +kernel

theorem middle_blocks_Int : skew3 VInt TInt UInt =
    FiniteData16.middleInt.submatrix tripleIndex tripleIndex := by decide +kernel

theorem stack_blocks_Int : col3 VInt TInt UInt =
    FiniteData16.stackInt.submatrix tripleIndex (Equiv.refl I) := by decide +kernel

theorem D1_toMatrix : LinearMap.toMatrix tripleBasis basis D1 = row3 V T U := by
  ext i j
  rcases j with j | j
  · simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply, D1_apply,
      basis_eq_basisWord, ← regular_apply, row3, Matrix.fromCols, V]
  · rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply, D1_apply,
        basis_eq_basisWord, ← regular_apply, row3, Matrix.fromCols, T, U]

theorem middleMap_toMatrix : LinearMap.toMatrix tripleBasis tripleBasis middleMap =
    skew3 V T U := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
      middleMap_apply, basis_eq_basisWord, ← regular_apply, skew3, row3,
      Matrix.fromRows, Matrix.of, Sum.elim, Matrix.fromCols, V, T, U]
  · rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
        middleMap_apply, basis_eq_basisWord, ← regular_apply, skew3, row3,
        Matrix.fromRows, Matrix.of, Sum.elim, Matrix.fromCols, V, T, U]
  · rcases i with i | i <;>
      simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
        middleMap_apply, basis_eq_basisWord, ← regular_apply, skew3, row3,
        Matrix.fromRows, Matrix.of, Sum.elim, Matrix.fromCols, V, T, U]
  · rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
        middleMap_apply, basis_eq_basisWord, ← regular_apply, skew3, row3,
        Matrix.fromRows, Matrix.of, Sum.elim, Matrix.fromCols, V, T, U]

theorem stackMap_toMatrix : LinearMap.toMatrix basis tripleBasis stackMap = col3 V T U := by
  ext i j
  rcases i with i | i
  · simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
      stackMap_apply, basis_eq_basisWord, ← regular_apply, col3, Matrix.fromRows, Matrix.of, Sum.elim, V]
  · rcases i with i | i <;>
      simp [LinearMap.toMatrix_apply, tripleBasis, Module.Basis.prod_apply,
        stackMap_apply, basis_eq_basisWord, ← regular_apply, col3, Matrix.fromRows, Matrix.of, Sum.elim, T, U]

theorem D1_toMatrix_certificate : LinearMap.toMatrix tripleBasis basis D1 =
    (FiniteKoszul16.d1 (K := ℚ)).submatrix (Equiv.refl I) tripleIndex := by
  rw [D1_toMatrix]
  have h := congrArg (FiniteKoszul16.castMat (K := ℚ)) d1_blocks_Int
  have hc : row3 V T U = FiniteKoszul16.castMat (K := ℚ) (row3 VInt TInt UInt) := by
    ext i j
    rcases j with j | (j | j) <;>
      simp [row3, Matrix.fromCols, FiniteKoszul16.castMat,
        V_eqInt, T_eqInt, U_eqInt, castMatrix]
  rw [hc]
  exact h

theorem middleMap_toMatrix_certificate : LinearMap.toMatrix tripleBasis tripleBasis middleMap =
    (FiniteKoszul16.middle (K := ℚ)).submatrix tripleIndex tripleIndex := by
  rw [middleMap_toMatrix]
  have h := congrArg (FiniteKoszul16.castMat (K := ℚ)) middle_blocks_Int
  have hc : skew3 V T U = FiniteKoszul16.castMat (K := ℚ) (skew3 VInt TInt UInt) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [skew3, row3, Matrix.fromRows, Matrix.of, Sum.elim, Matrix.fromCols, FiniteKoszul16.castMat,
        V_eqInt, T_eqInt, U_eqInt, castMatrix]
  rw [hc]
  exact h

theorem stackMap_toMatrix_certificate : LinearMap.toMatrix basis tripleBasis stackMap =
    (FiniteKoszul16.stack (K := ℚ)).submatrix tripleIndex (Equiv.refl I) := by
  rw [stackMap_toMatrix]
  have h := congrArg (FiniteKoszul16.castMat (K := ℚ)) stack_blocks_Int
  have hc : col3 V T U = FiniteKoszul16.castMat (K := ℚ) (col3 VInt TInt UInt) := by
    ext i j
    rcases i with i | (i | i) <;>
      simp [col3, Matrix.fromRows, Matrix.of, Sum.elim, FiniteKoszul16.castMat,
        V_eqInt, T_eqInt, U_eqInt, castMatrix]
  rw [hc]
  exact h

theorem D1_rank : Module.finrank ℚ (LinearMap.range D1) = 8 := by
  have h := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix tripleBasis basis D1) basis tripleBasis
  rw [Matrix.toLin_toMatrix] at h
  rw [← h, D1_toMatrix_certificate, Matrix.rank_submatrix, FiniteKoszul16.d1_rank]

theorem middleMap_rank : Module.finrank ℚ (LinearMap.range middleMap) = 18 := by
  have h := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix tripleBasis tripleBasis middleMap) tripleBasis tripleBasis
  rw [Matrix.toLin_toMatrix] at h
  rw [← h, middleMap_toMatrix_certificate, Matrix.rank_submatrix, FiniteKoszul16.middle_rank]

theorem stackMap_rank : Module.finrank ℚ (LinearMap.range stackMap) = 8 := by
  have h := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix basis tripleBasis stackMap) tripleBasis basis
  rw [Matrix.toLin_toMatrix] at h
  rw [← h, stackMap_toMatrix_certificate, Matrix.rank_submatrix, FiniteKoszul16.stack_rank]

theorem D2_rank : Module.finrank ℚ (LinearMap.range D2) = 18 := by
  have h : Module.finrank ℚ (LinearMap.range middleMap) =
      Module.finrank ℚ (LinearMap.range D2) := by
    rw [middleMap, LinearMap.range_comp]
    exact reverseSign.finrank_map_eq _
  rw [← h, middleMap_rank]

theorem D3_rank : Module.finrank ℚ (LinearMap.range D3) = 8 := by
  have h : Module.finrank ℚ (LinearMap.range stackMap) =
      Module.finrank ℚ (LinearMap.range D3) := by
    rw [stackMap, LinearMap.range_comp]
    exact reverseSign.finrank_map_eq _
  rw [← h, stackMap_rank]

end Gerstenhaber.LocalTorCounterexample.ActualRanks16
