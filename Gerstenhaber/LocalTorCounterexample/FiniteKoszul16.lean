module

public import Gerstenhaber.LocalTorCounterexample.FiniteData16

/-! Kernel-backed integer rank certificates for the homogeneous source.
The three matrices are rank interfaces in their stated bases. They are
not assumed to be one chain complex or an actual local Tor calculation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Gerstenhaber.LocalTorCounterexample.FiniteKoszul16

open FiniteData16
open scoped Matrix

theorem d1_factor_Int : d1BasisInt*d1CoordinatesInt=d1Int := by decide
theorem d1_inverse_Int : d1MinorInverseInt*d1Int.submatrix d1Rows d1Cols=1 := by decide
theorem middle_factor_Int : middleBasisInt*middleCoordinatesInt=middleInt := by decide
theorem middle_inverse_Int :
    middleMinorInverseInt*middleInt.submatrix middleRows middleCols=1 := by decide
theorem stack_factor_Int : stackBasisInt*stackCoordinatesInt=stackInt := by decide
theorem stack_inverse_Int :
    stackMinorInverseInt*stackInt.submatrix stackRows stackCols=1 := by decide

variable {K : Type*} [Field K]

def castMat {m n : Type*} (A : Matrix m n ℤ) : Matrix m n K :=
  A.map (Int.castRingHom K)

theorem castMat_mul {m n o : Type*} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n o ℤ) :
    castMat (K:=K) (A*B)=castMat A*castMat B := Matrix.map_mul

theorem castMat_one {n : Type*} [DecidableEq n] :
    castMat (K:=K) (1 : Matrix n n ℤ)=1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem castMat_submatrix {m n a b : Type*} (A : Matrix m n ℤ)
    (r : a → m) (c : b → n) :
    castMat (K:=K) (A.submatrix r c)=(castMat A).submatrix r c := rfl

def d1 : Matrix (Fin 16) (Fin 48) K := castMat d1Int
def middle : Matrix (Fin 48) (Fin 48) K := castMat middleInt
def stack : Matrix (Fin 48) (Fin 16) K := castMat stackInt

theorem rank_eq_of_factor_minor {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin m) (Fin r) K) (C : Matrix (Fin r) (Fin n) K)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n)
    (L : Matrix (Fin r) (Fin r) K)
    (hfactor : B*C=A) (hinverse : L*A.submatrix rows cols=1) :
    A.rank=r := by
  apply le_antisymm
  · calc
      A.rank=(B*C).rank := congrArg Matrix.rank hfactor.symm
      _≤B.rank := Matrix.rank_mul_le_left _ _
      _≤r := Matrix.rank_le_width _
  · have hlow : r≤(A.submatrix rows cols).rank := by
      have h := Matrix.rank_mul_le_right L (A.submatrix rows cols)
      simpa only [hinverse,Matrix.rank_one,Fintype.card_fin] using h
    exact hlow.trans (Matrix.rank_submatrix_le _ _ _)

theorem d1_rank : (d1 (K:=K)).rank=8 := by
  apply rank_eq_of_factor_minor (d1 (K:=K))
    (castMat d1BasisInt) (castMat d1CoordinatesInt)
    d1Rows d1Cols (castMat d1MinorInverseInt)
  · simp only [d1,←castMat_mul,d1_factor_Int]
  · simp only [d1,←castMat_submatrix,←castMat_mul,d1_inverse_Int,castMat_one]

theorem middle_rank : (middle (K:=K)).rank=18 := by
  apply rank_eq_of_factor_minor (middle (K:=K))
    (castMat middleBasisInt) (castMat middleCoordinatesInt)
    middleRows middleCols (castMat middleMinorInverseInt)
  · simp only [middle,←castMat_mul,middle_factor_Int]
  · simp only [middle,←castMat_submatrix,←castMat_mul,middle_inverse_Int,castMat_one]

theorem stack_rank : (stack (K:=K)).rank=8 := by
  apply rank_eq_of_factor_minor (stack (K:=K))
    (castMat stackBasisInt) (castMat stackCoordinatesInt)
    stackRows stackCols (castMat stackMinorInverseInt)
  · simp only [stack,←castMat_mul,stack_factor_Int]
  · simp only [stack,←castMat_submatrix,←castMat_mul,stack_inverse_Int,castMat_one]

end Gerstenhaber.LocalTorCounterexample.FiniteKoszul16
