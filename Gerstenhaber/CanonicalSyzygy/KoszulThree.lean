module

public import Gerstenhaber.DP2.LinearRow.OperatorResolution
public import Mathlib.Tactic.Abel

/-!
The actual three-coordinate Koszul differentials.  The elementary reduction
lemmas in this file are used with polynomial displacement operators; they do
not assume a vanishing statement about the canonical syzygy square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Gerstenhaber.CanonicalSyzygy

open Gerstenhaber.DP2.LinearRow

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev KoszulTriple (M : Type*) := M × M × M

/-- Degree one to degree zero, in coordinate order 0,1,2. -/
def koszulD1 (d e f : Module.End R M) : KoszulTriple M →ₗ[R] M :=
  d.coprod (e.coprod f)

/-- Degree two to degree one, in exterior order 01,02,12. -/
def koszulD2 (d e f : Module.End R M) :
    KoszulTriple M →ₗ[R] KoszulTriple M where
  toFun v := (-e v.1-f v.2.1, d v.1-f v.2.2, d v.2.1+e v.2.2)
  map_add' v w := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> abel
  map_smul' a v := by
    ext <;> simp [map_smul,smul_sub,smul_add]

/-- Degree three to degree two. -/
def koszulD3 (d e f : Module.End R M) : M →ₗ[R] KoszulTriple M :=
  f.prod ((-e).prod d)

@[simp] theorem koszulD1_apply (d e f : Module.End R M) (v : KoszulTriple M) :
    koszulD1 d e f v=d v.1+(e v.2.1+f v.2.2) := rfl

@[simp] theorem koszulD2_apply (d e f : Module.End R M) (v : KoszulTriple M) :
    koszulD2 d e f v=(-e v.1-f v.2.1, d v.1-f v.2.2,
      d v.2.1+e v.2.2) := rfl

@[simp] theorem koszulD3_apply (d e f : Module.End R M) (v : M) :
    koszulD3 d e f v=(f v,-e v,d v) := rfl

theorem end_commute_apply {d e : Module.End R M} (h : Commute d e) (v : M) :
    d (e v)=e (d v) := DFunLike.congr_fun h.eq v

theorem koszulD1_D2_apply (d e f : Module.End R M)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f)
    (v : KoszulTriple M) : koszulD1 d e f (koszulD2 d e f v)=0 := by
  simp only [koszulD1_apply,koszulD2_apply,map_add,map_sub,map_neg,
    end_commute_apply hde,end_commute_apply hdf,end_commute_apply hef]
  abel

theorem koszulD2_D3_apply (d e f : Module.End R M)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f)
    (v : M) : koszulD2 d e f (koszulD3 d e f v)=0 := by
  ext <;> simp only [koszulD2_apply,koszulD3_apply,map_neg,
    end_commute_apply hde,end_commute_apply hdf,end_commute_apply hef,
    Prod.fst_zero,Prod.snd_zero] <;> abel

theorem koszulD1_comp_D2 (d e f : Module.End R M)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f) :
    (koszulD1 d e f).comp (koszulD2 d e f)=0 := by
  apply LinearMap.ext
  intro v
  exact koszulD1_D2_apply d e f hde hdf hef v

theorem koszulD2_comp_D3 (d e f : Module.End R M)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f) :
    (koszulD2 d e f).comp (koszulD3 d e f)=0 := by
  apply LinearMap.ext
  intro v
  exact koszulD2_D3_apply d e f hde hdf hef v

theorem koszulD3_injective (d e f : Module.End R M)
    (hd : Function.Injective d) : Function.Injective (koszulD3 d e f) := by
  intro v w h
  exact hd (congrArg (fun z : KoszulTriple M => z.2.2) h)

section Reduction

variable {W U : Type*} [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

theorem quotient_operator_zero (d : Module.End R M) (π : M →ₗ[R] W)
    (hexact : LinearMap.range d=LinearMap.ker π) (v : M) : π (d v)=0 := by
  have hv : d v ∈ LinearMap.ker π := by
    rw [←hexact]
    exact ⟨v,rfl⟩
  exact hv

/-- Exactness in degree two only needs regularity of the first two
coordinates.  The polynomial construction below supplies these data. -/
theorem koszulD3_exact (d e f : Module.End R M) (π : M →ₗ[R] W)
    (s : Module.End R W)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f)
    (hd : Function.Injective d)
    (hexact : LinearMap.range d=LinearMap.ker π)
    (he : π.comp e=s.comp π) (hs : Function.Injective s) :
    LinearMap.range (koszulD3 d e f)=LinearMap.ker (koszulD2 d e f) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact koszulD2_D3_apply d e f hde hdf hef v
  · intro v hv
    have hv₂ : d v.1-f v.2.2=0 := congrArg (fun z : KoszulTriple M => z.2.1) hv
    have hv₃ : d v.2.1+e v.2.2=0 := congrArg (fun z : KoszulTriple M => z.2.2) hv
    have hπd := quotient_operator_zero d π hexact
    have heq (x : M) : π (e x)=s (π x) := DFunLike.congr_fun he x
    have hπ := congrArg π hv₃
    simp only [map_add,hπd,heq,zero_add,map_zero] at hπ
    have hzero : π v.2.2=0 := hs (hπ.trans s.map_zero.symm)
    have hmem : v.2.2 ∈ LinearMap.range d := by
      rw [hexact]
      exact hzero
    obtain ⟨w,hw⟩ := hmem
    have ha : f w=v.1 := by
      apply hd
      calc
        d (f w)=f (d w) := end_commute_apply hdf w
        _=f v.2.2 := congrArg f hw
        _=d v.1 := (sub_eq_zero.mp hv₂).symm
    have hb : -e w=v.2.1 := by
      apply hd
      calc
        d (-e w)=-e (d w) := by rw [map_neg,end_commute_apply hde]
        _=-e v.2.2 := congrArg (fun x => -e x) hw
        _=d v.2.1 := (eq_neg_of_add_eq_zero_left hv₃).symm
    exact ⟨w,Prod.ext ha (Prod.ext hb hw)⟩

/-- Lift the actual two-coordinate syzygy on the first quotient. -/
theorem koszulD2_exact (d e f : Module.End R M) (π : M →ₗ[R] W)
    (s t : Module.End R W)
    (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f)
    (hd : Function.Injective d) (hπ : Function.Surjective π)
    (hexact : LinearMap.range d=LinearMap.ker π)
    (he : π.comp e=s.comp π) (hf : π.comp f=t.comp π)
    (hpair : LinearMap.range (regularPairRelation s t)=
      LinearMap.ker (regularPairDifferential s t)) :
    LinearMap.range (koszulD2 d e f)=LinearMap.ker (koszulD1 d e f) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact koszulD1_D2_apply d e f hde hdf hef v
  · intro v hv
    have hπd := quotient_operator_zero d π hexact
    have heq (x : M) : π (e x)=s (π x) := DFunLike.congr_fun he x
    have hfq (x : M) : π (f x)=t (π x) := DFunLike.congr_fun hf x
    have hvπ : (π v.2.1,π v.2.2) ∈
        LinearMap.ker (regularPairDifferential s t) := by
      change s (π v.2.1)+t (π v.2.2)=0
      have h := congrArg π hv
      change π (d v.1+(e v.2.1+f v.2.2))=π 0 at h
      simpa only [map_add,hπd,heq,hfq,zero_add,map_zero] using h
    rw [←hpair] at hvπ
    obtain ⟨a,ha⟩ := hvπ
    have hay : -t a=π v.2.1 := congrArg Prod.fst ha
    have haz : s a=π v.2.2 := congrArg Prod.snd ha
    obtain ⟨c,hc⟩ := hπ a
    have hy : v.2.1+f c ∈ LinearMap.range d := by
      rw [hexact]
      change π (v.2.1+f c)=0
      rw [map_add,hfq,hc,←hay]
      exact neg_add_cancel _
    have hz : v.2.2-e c ∈ LinearMap.range d := by
      rw [hexact]
      change π (v.2.2-e c)=0
      rw [map_sub,heq,hc,←haz,sub_self]
    obtain ⟨a',ha'⟩ := hy
    obtain ⟨b',hb'⟩ := hz
    have hdzero : d (v.1+e a'+f b')=0 := by
      calc
        d (v.1+e a'+f b')=d v.1+(e v.2.1+f v.2.2) := by
          simp only [map_add,end_commute_apply hde,end_commute_apply hdf,
            ha',hb',map_sub,end_commute_apply hef]
          abel
        _=0 := hv
    have hsum : v.1+e a'+f b'=0 := hd (hdzero.trans d.map_zero.symm)
    have hx : -e a'-f b'=v.1 := by
      apply sub_eq_zero.mp
      calc
        (-e a'-f b')-v.1=-(v.1+e a'+f b') := by abel
        _=0 := by rw [hsum,neg_zero]
    refine ⟨(a',b',c),Prod.ext hx (Prod.ext ?_ ?_)⟩
    · change d a'-f c=v.2.1
      rw [ha',add_sub_cancel_right]
    · change d b'+e c=v.2.2
      rw [hb',sub_add_cancel]

/-- Augmentation exactness is obtained from the quotient's actual
two-coordinate augmentation, not from a dimension calculation. -/
theorem koszulD1_exact (d e f : Module.End R M) (π : M →ₗ[R] W)
    (s t : Module.End R W) (ε : W →ₗ[R] U)
    (hπ : Function.Surjective π)
    (hexact : LinearMap.range d=LinearMap.ker π)
    (he : π.comp e=s.comp π) (hf : π.comp f=t.comp π)
    (hε : LinearMap.range (regularPairDifferential s t)=LinearMap.ker ε) :
    LinearMap.range (koszulD1 d e f)=LinearMap.ker (ε.comp π) := by
  have hπd := quotient_operator_zero d π hexact
  have heq (x : M) : π (e x)=s (π x) := DFunLike.congr_fun he x
  have hfq (x : M) : π (f x)=t (π x) := DFunLike.congr_fun hf x
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hmem : s (π v.2.1)+t (π v.2.2) ∈ LinearMap.ker ε := by
      rw [←hε]
      exact ⟨(π v.2.1,π v.2.2),rfl⟩
    change ε (s (π v.2.1)+t (π v.2.2))=0 at hmem
    change ε (π (d v.1+(e v.2.1+f v.2.2)))=0
    simpa only [map_add,hπd,heq,hfq,zero_add] using hmem
  · intro v hv
    have hmem : π v ∈ LinearMap.range (regularPairDifferential s t) := by
      rw [hε]
      exact hv
    obtain ⟨⟨a,b⟩,hab⟩ := hmem
    obtain ⟨y,hy⟩ := hπ a
    obtain ⟨z,hz⟩ := hπ b
    have hx : v-(e y+f z) ∈ LinearMap.range d := by
      rw [hexact]
      change π (v-(e y+f z))=0
      rw [map_sub,map_add,heq,hfq,hy,hz]
      exact sub_eq_zero.mpr hab.symm
    obtain ⟨x,hx⟩ := hx
    refine ⟨(x,y,z),?_⟩
    change d x+(e y+f z)=v
    rw [hx,sub_add_cancel]

end Reduction

end Gerstenhaber.CanonicalSyzygy
