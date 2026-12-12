import Scale
namespace MultiVisit.Scale
open Finset

variable (a : Scale)

def holes : NSet := (Icc 1 (a.k-2)).biUnion fun j =>
  Ioc (j*a.C-a.m) (j*a.C)

theorem hole_at {t : ℕ} : t ∈ a.holes ↔ ∃ j, 1 ≤ j ∧ j ≤ a.k-2 ∧
    j*a.C-a.m < t ∧ t ≤ j*a.C := by
  simp only [holes,mem_biUnion,mem_Icc,mem_Ioc,and_assoc]

lemma holes_size : a.holes.card ≤ (a.k-2)*a.m := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x ∈ Icc 1 (a.k-2), a.m := sum_le_sum fun j _ => by rw [Nat.card_Ioc]; omega
    _ = _ := by simp [Nat.card_Icc]

lemma short_holes {t : ℕ} (h : t ∈ a.holes) :
    (t ≤ 2*a.R ∨ 2*a.R+16*a.m < t+a.m) ∧ t < a.U := by
  obtain ⟨j,_,hi,lo,b⟩ := a.hole_at.mp h
  refine ⟨?_,(b.trans (Nat.mul_le_mul_right a.C hi)).trans_lt a.middle⟩
  rcases le_or_gt j a.h with f|f
  · exact Or.inl (b.trans ((Nat.mul_le_mul_right a.C f).trans a.left))
  · have y := a.right.trans_le (Nat.mul_le_mul_right a.C f)
    right; omega

lemma period_pos : 0 < a.C-a.m := by have := a.short; omega
lemma scale_pos : 0 < a.S := by have := a.wide; omega
lemma blk : a.m < a.C := by have := a.short; omega
lemma Rpos : 0 < a.R := by have := a.after; omega

def puncture (j i : ℕ) := j*a.C-a.m+i
theorem slot_at {j i : ℕ} (hj : 1 ≤ j) (hi : 1 ≤ i) (im : i ≤ a.m) :
    j*a.C-a.m < a.puncture j i ∧ a.puncture j i ≤ j*a.C := by
  have hb := Nat.mul_le_mul_right a.C hj
  have hm := a.blk
  unfold puncture; omega

lemma slot_hole {j i : ℕ} (hj : 1 ≤ j) (jk : j ≤ a.k-2) (hi : i ∈ Icc 1 a.m) :
    a.puncture j i ∈ a.holes := by
  exact a.hole_at.mpr ⟨j,hj,jk,a.slot_at hj (mem_Icc.mp hi).1 (mem_Icc.mp hi).2⟩

lemma spacing {i j : ℕ} (h : i < j) : i*a.C ≤ j*a.C-a.m := by
  have g := Nat.mul_le_mul_right a.C (show i+1 ≤ j from h)
  rw [Nat.succ_mul] at g; have := a.blk; omega

lemma slot_inj {j v i r : ℕ} (hj : 1 ≤ j) (hv : 1 ≤ v) (hi : i ∈ Icc 1 a.m)
    (hr : r ∈ Icc 1 a.m) (eq : a.puncture j i = a.puncture v r) : j=v ∧ i=r := by
  have x := a.slot_at hj (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have y := a.slot_at hv (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  rcases lt_trichotomy j v with s|rfl|s
  · have := a.spacing s; omega
  · unfold puncture at eq; omega
  · have := a.spacing s; omega

lemma holes_onto {t : ℕ} (h : t ∈ a.holes) :
    ∃ i ∈ Icc 1 a.m, ∃ j, 1 ≤ j ∧ j ≤ a.k-2 ∧ a.puncture j i=t := by
  obtain ⟨j,hj,hk,hl,hh⟩ := a.hole_at.mp h
  exact ⟨t-(j*a.C-a.m),mem_Icc.mpr (by omega),j,hj,hk,by unfold puncture; omega⟩

def free (r : ℕ) := r+((r-1)/(a.C-a.m))*a.m

lemma free_strict : StrictMono a.free := by
  intro i j h
  have g := Nat.mul_le_mul_right a.m
    (Nat.div_le_div_right (c:=a.C-a.m) (Nat.sub_le_sub_right h.le 1))
  unfold free; omega

lemma free_step {x y : ℕ} (hx : 0 < x) (hy : y < x+(a.C-a.m)) :
    a.free y ≤ y + ((x-1)/(a.C-a.m))*a.m + a.m := by
  have z := Nat.div_le_div_right (c:=a.C-a.m) (by omega : y-1 ≤ x-1+(a.C-a.m))
  rw [Nat.add_div_right _ a.period_pos] at z
  have g := Nat.mul_le_mul_right a.m z
  rw [Nat.succ_mul] at g
  unfold free; omega

theorem free_at {r : ℕ} (hr : 1 ≤ r) (hs : r ≤ a.k*a.S) :
    a.free r ∈ Ioc 0 (2*a.R) ∧ a.free r ∉ a.holes := by
  let q := (r-1)/(a.C-a.m)
  have x : q*(a.C-a.m) ≤ r-1 := Nat.div_mul_le_self _ _
  have y : r-1 < (q+1)*(a.C-a.m) := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ a.period_pos
  have z : a.free r = r+q*a.m := rfl
  have p := a.period_pos
  have m := a.blk
  have qh : q ≤ a.h := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul p).mpr (by
      change r-1 < (a.h+1)*(a.C-a.m)
      rw [Nat.mul_sub,Nat.succ_mul a.h a.m]
      have w := a.right; have b := a.bridge; omega)
  have qm := Nat.mul_le_mul_right a.m qh
  rw [Nat.mul_sub] at x
  rw [Nat.mul_sub,Nat.succ_mul q a.m] at y
  have b := a.bridge
  refine ⟨mem_Ioc.mpr (by omega),?_⟩
  intro bad
  obtain ⟨j,_,_,lo,hi⟩ := a.hole_at.mp bad
  rcases le_or_gt j q with jq|jq
  · have := Nat.mul_le_mul_right a.C jq; omega
  · have := Nat.mul_le_mul_right a.C (show q+1 ≤ j from jq); omega

theorem free_onto {t : ℕ} (ht : 0 < t) (tu : t ≤ 2*a.R) (out : t ∉ a.holes) :
    ∃ r, 1 ≤ r ∧ r ≤ a.k*a.S ∧ a.free r=t := by
  let q := (t-1)/a.C
  have c : 0 < a.C := by have := a.blk; omega
  have l : q*a.C ≤ t-1 := Nat.div_mul_le_self _ _
  have y : t-1 < (q+1)*a.C := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ c
  have mh := a.right
  have qh : q ≤ a.h := by
    by_contra! h
    have w := Nat.mul_le_mul_right a.C (show a.h+1 ≤ q from h); omega
  have m := a.blk
  have high : t ≤ (q+1)*a.C-a.m := by
    by_cases gt : q = a.h
    · rw [gt]; omega
    · exact le_of_not_gt fun g => out (a.hole_at.mpr
        ⟨q+1,Nat.succ_pos q,(show q < a.h from lt_of_le_of_ne qh gt).trans_le a.hp',g,by omega⟩)
  let r := t-q*a.m
  have qm := Nat.mul_le_mul_left q m.le
  have r0 : 1 ≤ r := by unfold r; omega
  have q1 : (q+1)*a.m = q*a.m+a.m := Nat.succ_mul _ _
  have tr : r+q*a.m=t := by unfold r; omega
  have bound : r ≤ (q+1)*(a.C-a.m) := by rw [Nat.mul_sub,q1]; omega
  have fl : (r-1)/(a.C-a.m)=q := Nat.div_eq_of_lt_le
    (by rw [Nat.mul_sub]; omega) (by omega)
  have total := a.bridge
  refine ⟨r,r0,?_,by unfold free; rw [fl,tr]⟩
  rcases lt_or_eq_of_le qh with e|e
  · have w := bound.trans (Nat.mul_le_mul_right (a.C-a.m) (show q+1 ≤ a.h from e))
    rw [Nat.mul_sub] at w
    have := a.left; omega
  · rw [e] at tr; omega

#print axioms slot_inj
#print axioms free_at
#print axioms free_onto
end MultiVisit.Scale
