import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace MultiVisit
open Finset

def H (l u : ℕ) : ℚ :=
  ((u-l:ℕ):ℚ) * ((u:ℚ)+l+1) / (2*u*(l+1))

theorem chord {l u : ℕ} (hu : 0 < u) :
   (∑ j ∈ Ioc l u, 1/(j:ℚ)) ≤ H l u := by
  have rev : (∑ j ∈ Ioc l u, ((u:ℚ)+l+1-j)) = ∑ j ∈ Ioc l u, (j:ℚ) := by
    refine sum_bij' (fun i _ => u+l+1-i) (fun i _ => u+l+1-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; obtain ⟨a,b⟩ := mem_Ioc.mp hi
    · exact mem_Ioc.mpr (by omega)
    · exact mem_Ioc.mpr (by omega)
    · omega
    · omega
    · rw [Nat.cast_sub (by omega : i ≤ u+l+1)]; simp
  have dbl : (∑ j ∈ Ioc l u, ((u:ℚ)+l+1-j)) * 2 = ((u-l:ℕ):ℚ) * ((u:ℚ)+l+1) := by
    conv_lhs => rw [mul_two]; rhs; rw [rev]
    rw [←sum_add_distrib]
    simp only [sub_add_cancel,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  calc
    _ ≤ ∑ j ∈ Ioc l u, ((u:ℚ)+l+1-j) / (u*(l+1)) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨a,b⟩ := mem_Ioc.mp hj
      have hj' : 0 < j := by omega
      have hl : (l:ℚ)+1 ≤ j := by exact_mod_cast a
      have hr : (j:ℚ) ≤ u := by exact_mod_cast b
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
    _ = H l u := by
      simp_rw [div_eq_mul_inv]
      rw [←sum_mul,H,←dbl]
      field_simp

structure Track where
  a : ℕ
  b : ℕ
  p : ℕ
  w : ℕ
  c : ℕ

def band : Fin 8 → Track
  | 0 => ⟨2,3,0,18,1⟩
  | 1 => ⟨3,4,0,18,1⟩
  | 2 => ⟨4,5,0,9,1⟩
  | 3 => ⟨5,6,0,6,2⟩
  | 4 => ⟨5,6,2,3,1⟩
  | 5 => ⟨6,7,0,3,1⟩
  | 6 => ⟨7,8,2,1,1⟩
  | 7 => ⟨7,8,6,2,2⟩

def Track.lower (r : Track) (q : ℕ) := (q+r.p)/r.b
def Track.upper (r : Track) (q : ℕ) := (q+r.p)/r.a
def Track.major (r : Track) (q : ℕ) : ℚ :=
  (r.w:ℚ)/18 * H (r.lower q) (r.upper q)

def Track.roundUp (r : Track) (q : ℕ) : ℕ :=
  let u := r.upper q
  let l := r.lower q
  (1000 * r.w * (u-l) * (u+l+1)) / (u*(l+1)) + 1

def eight (f : Track → ℕ) :=
  f (band 0) + f (band 1) + f (band 2) + f (band 3) +
  f (band 4) + f (band 5) + f (band 6) + f (band 7)

set_option maxRecDepth 5000 in
lemma short_bound : ∀ i : Fin 492, eight (fun r => r.roundUp (i.val+8)) ≤ 35820 := by
  decide +kernel

lemma well : ∀ i : Fin 8, 0 < (band i).a ∧ (band i).a ≤ (band i).b ∧ (band i).b ≤ 8 := by
  decide

lemma pos_upper {q : ℕ} (hq : 8 ≤ q) (i : Fin 8) : 0 < (band i).upper q := by
  obtain ⟨p,b,c⟩ := well i
  exact (Nat.le_div_iff_mul_le p).mpr (by omega)

lemma round_le (r : Track) {q : ℕ} (h : 0 < r.upper q) :
    r.major q ≤ (r.roundUp q : ℚ)/36000 := by
  let u := r.upper q
  let l := r.lower q
  have up : 0 < u := h
  have sharp : 1000 * r.w * (u-l) * (u+l+1) ≤ u*(l+1)*r.roundUp q :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < u*(l+1))).le
  have t : (1000:ℚ) * r.w * ((u-l:ℕ):ℚ) * ((u:ℚ)+l+1) ≤
      (u:ℚ)*(l+1)*r.roundUp q := by exact_mod_cast sharp
  change (r.w:ℚ)/18 * (((u-l:ℕ):ℚ) * ((u:ℚ)+l+1) / (2*u*(l+1))) ≤ _
  field_simp
  linarith only [t]

lemma eight_eq (f : Track → ℕ) : ∑ i, f (band i) = eight f := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,eight,add_assoc]
  rfl

lemma cells {q : ℕ} (hq : 8 ≤ q) (small : q < 500) :
    ∑ i, (band i).major q ≤ 199/200 := by
  have b : eight (fun r => r.roundUp q) ≤ 35820 := by
    have x := short_bound ⟨q-8,by omega⟩
    simpa only [Nat.sub_add_cancel hq] using x
  have c : ((∑ i, (band i).roundUp q : ℕ):ℚ) ≤ 35820 := by
    exact_mod_cast (eight_eq (fun r => r.roundUp q)).le.trans b
  calc
    _ ≤ ∑ i, ((band i).roundUp q : ℚ) / 36000 := sum_le_sum fun i _ => round_le _ (pos_upper hq i)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      rw [←sum_mul,←Nat.cast_sum]
      linarith

def Track.area (r : Track) : ℚ :=
  ((r.b:ℚ)/r.a - (r.a:ℚ)/r.b)/2

lemma long_row (r : Track) {q : ℕ} (hq : 8 ≤ q)
    (ha : 0 < r.a) (hab : r.a ≤ r.b) (hbq : r.b ≤ 8) :
    r.major q ≤ (r.w:ℚ)/18 * r.area + ((r.w:ℚ)/18 * r.b) / q := by
  let u := r.upper q
  let l := r.lower q
  have hb := ha.trans_le hab
  have air : q+r.p < r.b*(l+1) := Nat.lt_mul_div_succ _ hb
  have ain : u*r.a ≤ q+r.p := Nat.div_mul_le_self _ _
  have ap : 0 < (r.a:ℚ) := by exact_mod_cast ha
  have bp : 0 < (r.b:ℚ) := by exact_mod_cast hb
  have up : 0 < (u:ℚ) := by
    have hh : 0 < u := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    exact_mod_cast hh
  have qp : 0 < (q:ℚ) := by exact_mod_cast (by omega : 0 < q)
  have rat : (u:ℚ)*r.a ≤ (r.b:ℚ)*(l+1) := by exact_mod_cast ain.trans air.le
  have ray : (q:ℚ) ≤ (r.b:ℚ)*(l+1) := by exact_mod_cast (Nat.le_add_right q _).trans air.le
  have bnd : H l u ≤ r.area + (r.b:ℚ)/q := by
    by_cases e : l < u
    · have uv : (l:ℚ)+1 ≤ u := by exact_mod_cast e
      have p : (u:ℚ)/(l+1) ≤ (r.b:ℚ)/r.a := (div_le_div_iff₀ (by positivity) ap).mpr rat
      have n : (r.a:ℚ)/r.b ≤ ((l:ℚ)+1)/u := by
        rw [div_le_div_iff₀ bp up]; linarith only [rat]
      have x : (1:ℚ)/(l+1) ≤ (r.b:ℚ)/q := by
        rw [div_le_div_iff₀ (by positivity) qp]; linarith only [ray]
      have y : (1:ℚ)/u ≤ (1:ℚ)/(l+1) := one_div_le_one_div_of_le (by positivity) uv
      have ex : H l u = ((u:ℚ)/(l+1)-((l:ℚ)+1)/u)/2 + (1/u+1/((l:ℚ)+1))/2 := by
        rw [H,Nat.cast_sub e.le]; field_simp; ring
      rw [ex,Track.area]
      linarith only [p,n,x,y]
    · have ar : (r.a:ℚ) / r.b ≤ (r.b:ℚ) / r.a :=
        div_le_div₀ bp.le (by exact_mod_cast hab) ap (by exact_mod_cast hab)
      rw [H,Nat.sub_eq_zero_of_le (by omega : u ≤ l),Nat.cast_zero,zero_mul,zero_div,Track.area]
      exact add_nonneg (div_nonneg (sub_nonneg.mpr ar) (by norm_num)) (by positivity)
  rw [mul_div_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left bnd (by positivity)

lemma whole_area : ∑ i, ((band i).w:ℚ)/18 * (band i).area = 9683/10080 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide +kernel

lemma correction : ∑ i, ((band i).w:ℚ)/18 * (band i).b = 15 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide +kernel

theorem all_cells {q : ℕ} (hq : 8 ≤ q) :
    ∑ i, (band i).major q ≤ 199/200 := by
  by_cases small : q < 500
  · exact cells hq small
  have h500 : (500:ℚ) ≤ q := by exact_mod_cast le_of_not_gt small
  calc
    _ ≤ ∑ i, (((band i).w:ℚ)/18 * (band i).area + (((band i).w:ℚ)/18 * (band i).b) / q) :=
      sum_le_sum fun i _ => long_row _ hq (well i).1 (well i).2.1 (well i).2.2
    _ = 9683/10080 + 15/(q:ℚ) := by
      rw [sum_add_distrib,whole_area]
      simp_rw [div_eq_mul_inv _ (q:ℚ)]
      rw [←sum_mul,correction]
    _ ≤ 9683/10080+15/(500:ℚ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h500)
    _ ≤ _ := by norm_num

#print axioms chord
#print axioms short_bound
#print axioms all_cells

end MultiVisit
