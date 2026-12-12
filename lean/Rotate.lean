import Puncture
namespace MultiVisit.Scale
open Finset
variable (a : Scale)

def small : NSet := Ioc a.S (2*a.S)
lemma small_at {d : ℕ} : d ∈ a.small ↔ a.S < d ∧ d ≤ 2*a.S := mem_Ioc

def offset (j : ℕ) := (a.k+1-j)*a.m
def rotate (j i : ℕ) := if i ≤ a.m then a.offset j+i
  else if i ≤ a.offset j+a.m then i-a.m else i
def rank (d j : ℕ) := (j-1)*a.S + a.rotate j (d-a.S)
def cycle (d j : ℕ) := a.free (a.rank d j)

lemma span_at {j : ℕ} (hj : 1 ≤ j) (jk : j ≤ a.k) :
    a.m ≤ a.offset j ∧ a.offset j+a.m ≤ a.S := by
  have m := Nat.mul_le_mul_right a.m (show 1 ≤ a.k+1-j by omega)
  have k := Nat.mul_le_mul_right a.m (show a.k+1-j ≤ a.k by omega)
  have w := a.wide
  rw [show (a.k+1)*a.m=a.k*a.m+a.m by exact Nat.succ_mul _ _] at w
  unfold offset; omega

lemma rotate_cover {j r : ℕ} (hj : 1 ≤ j) (jk : j ≤ a.k) (hr : 1 ≤ r) (le : r ≤ a.S) :
    ∃ i, 1 ≤ i ∧ i ≤ a.S ∧ a.rotate j i = r := by
  obtain ⟨p,f⟩ := a.span_at hj jk
  by_cases h : r ≤ a.offset j
  · refine ⟨r+a.m,by omega,by omega,?_⟩
    unfold rotate; split_ifs <;> omega
  by_cases g : r ≤ a.offset j+a.m
  · refine ⟨r-a.offset j,by omega,by omega,?_⟩
    unfold rotate; split_ifs <;> omega
  exact ⟨r,hr,le,by unfold rotate; split_ifs <;> omega⟩

lemma rotate_inj {j i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (g : a.rotate j i = a.rotate j r) : i=r := by
  unfold rotate at g; split_ifs at g <;> omega

lemma rank_band {d j : ℕ} (hd : d ∈ a.small) (hj : 1 ≤ j) (jk : j ≤ a.k) :
    (j-1)*a.S < a.rank d j ∧ a.rank d j ≤ j*a.S := by
  have t := a.small_at.mp hd
  have q := a.span_at hj jk
  have id : j*a.S = (j-1)*a.S+a.S := by rw [←Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  unfold rank rotate
  split_ifs <;> omega

lemma cycle_place {d j : ℕ} (hd : d ∈ a.small) (hj : 1 ≤ j) (jk : j ≤ a.k) :
    a.cycle d j ∈ Ioc 0 (2*a.R) ∧ a.cycle d j ∉ a.holes := by
  obtain ⟨l,u⟩ := a.rank_band hd hj jk
  exact a.free_at (by omega) (u.trans (Nat.mul_le_mul_right _ jk))

lemma rank_chain {d i j e : ℕ} (hd : d ∈ a.small) (he : e ∈ a.small)
    (hi : 1 ≤ i) (hk : i ≤ a.k) (hj : 1 ≤ j) (jk : j ≤ a.k) (g : i < j) :
    a.rank d i < a.rank e j :=
  lt_of_le_of_lt ((a.rank_band hd hi hk).2.trans
      (Nat.mul_le_mul_right a.S (show i ≤ j-1 by omega))) (a.rank_band he hj jk).1

theorem cycle_inj {d i j e : ℕ} (hd : d ∈ a.small) (he : e ∈ a.small)
    (hi : 1 ≤ i) (hk : i ≤ a.k) (hj : 1 ≤ j) (jk : j ≤ a.k) (g : a.cycle d i = a.cycle e j) :
    d=e ∧ i=j := by
  have eq := a.free_strict.injective g
  rcases lt_trichotomy i j with h|rfl|h
  · exact False.elim ((a.rank_chain hd he hi hk hj jk h).ne eq)
  · have one := a.small_at.mp hd
    have two := a.small_at.mp he
    unfold rank at eq
    have z := a.rotate_inj (i:=d-a.S) (r:=e-a.S) (j:=i) (by omega) (by omega)
      (Nat.add_left_cancel eq)
    omega
  · exact False.elim ((a.rank_chain he hd hj jk hi hk h).ne eq.symm)

theorem cycle_onto {t : ℕ} (ht : 0 < t) (u : t ≤ 2*a.R) (out : t ∉ a.holes) :
    ∃ d ∈ a.small, ∃ j, 1 ≤ j ∧ j ≤ a.k ∧ a.cycle d j=t := by
  obtain ⟨r,p,b,e⟩ := a.free_onto ht u out
  let j := (r-1)/a.S+1
  have j1 : 1 ≤ j := Nat.succ_pos _
  have jk : j ≤ a.k := (Nat.div_lt_iff_lt_mul a.scale_pos).mpr (by omega)
  have l : (j-1)*a.S ≤ r-1 := Nat.div_mul_le_self _ _
  have y : r-1 < j*a.S := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ a.scale_pos
  have z : j*a.S = (j-1)*a.S+a.S := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel j1]
  obtain ⟨i,x,w,v⟩ := a.rotate_cover (r:=r-(j-1)*a.S) j1 jk (by omega) (by omega)
  refine ⟨a.S+i,a.small_at.mpr (by omega),j,j1,jk,?_⟩
  unfold cycle rank; rw [Nat.add_sub_cancel_left,v,Nat.add_sub_of_le (by omega),e]

lemma rotate_gap {j i : ℕ} (j1 : 1 ≤ j) (jk : j < a.k) (i1 : 1 ≤ i) :
    a.rotate (j+1) i ≤ a.rotate j i + a.m ∧ a.rotate (j+1) i + a.m ≤ a.rotate j i + i := by
  have shift : a.offset j = a.offset (j+1)+a.m := by
    unfold offset
    rw [←Nat.succ_mul,show (a.k+1-(j+1)).succ = a.k+1-j by omega]
  obtain ⟨h1,_⟩ := a.span_at (j:=j+1) (by omega) jk
  have z := a.span_at j1 jk.le
  unfold rotate; split_ifs <;> omega

lemma cycle_lead {d : ℕ} (hd : d ∈ a.small) : 0 < a.cycle d 1 ∧ a.cycle d 1 ≤ d := by
  have z := a.small_at.mp hd
  have p := a.rank_band hd le_rfl (show 1 ≤ a.k by have := a.k4; omega)
  have t : (a.rank d 1-1)/(a.C-a.m) = 0 := Nat.div_eq_of_lt (by
      have := a.short; omega)
  unfold cycle free
  rw [t,zero_mul,Nat.add_zero]
  omega

lemma cycle_gap {d j : ℕ} (hd : d ∈ a.small) (j1 : 1 ≤ j) (jk : j < a.k) :
    a.cycle d j < a.cycle d (j+1) ∧ a.cycle d (j+1) ≤ a.cycle d j+d := by
  have z := a.small_at.mp hd
  have u := a.rotate_gap (i:=d-a.S) j1 jk (by omega)
  have m : j*a.S = (j-1)*a.S+a.S := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel j1]
  have rg : a.rank d (j+1) ≤ a.rank d j+(a.S+a.m) ∧ a.rank d (j+1)+a.m ≤ a.rank d j+d := by
    simp only [rank,Nat.add_sub_cancel]; omega
  have g := a.rank_chain hd hd j1 jk.le (j:=j+1) (by omega) jk (by omega)
  have p := (a.rank_band hd j1 jk.le).1
  have w := a.short
  have grow := a.free_step (x:=a.rank d j) (y:=a.rank d (j+1)) (by omega) (by omega)
  refine ⟨a.free_strict g,?_⟩
  unfold cycle
  conv_rhs => lhs; unfold free
  omega

theorem cycle_safe {d j : ℕ} (hd : d ∈ a.small) (j1 : 1 ≤ j) (jk : j ≤ a.k) :
    (if j=1 then 0 else a.cycle d (j-1)) < a.cycle d j ∧
    a.cycle d j ≤ (if j=1 then 0 else a.cycle d (j-1))+d := by
  by_cases e : j=1
  · subst j; simpa using a.cycle_lead hd
  · have t := a.cycle_gap hd (j:=j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel j1] at t
    simpa only [if_neg e] using t

#print axioms cycle_inj
#print axioms cycle_onto
#print axioms cycle_safe
end MultiVisit.Scale
