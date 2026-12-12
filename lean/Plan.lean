import Model
namespace MultiVisit
open Finset
variable {a : Scale}

structure Plan (D : Data a) where
  idx : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  index : D.X.image idx=Icc 1 a.m
  first : D.X.image y=D.Y
  last : D.X.image z=D.Z

namespace Plan
variable {D : Data a} (P : Plan D)

def Exact := ∀ d ∈ D.X, d + P.y d = P.z d

theorem available (A : Data a) : Nonempty (Plan A) := by
  obtain ⟨f,h⟩ := image_exists (A:=A.X) (B:=Icc 1 a.m) (by simp [A.cardX,Nat.card_Icc])
  obtain ⟨y,t⟩ := image_exists (A.cardX.trans A.cardY.symm)
  obtain ⟨z,g⟩ := image_exists (A.cardX.trans A.cardZ.symm)
  exact ⟨⟨f,y,z,h,t,g⟩⟩

theorem exact_plan (h : Matches D.X D.Y D.Z) : ∃ P : Plan D, P.Exact := by
  obtain ⟨f,s⟩ := image_exists (A:=D.X) (B:=Icc 1 a.m) (by simp [D.cardX,Nat.card_Icc])
  obtain ⟨y,z,t,u,v⟩ := h
  exact ⟨⟨f,y,z,s,t,u⟩,v⟩

def chosen (x j : ℕ) : ℕ :=
  if j=a.k then P.z x else if j=a.k-1 then P.y x else a.puncture j (P.idx x)

lemma first_row {x j : ℕ} (hj : j ≤ a.k-2) : P.chosen x j=a.puncture j (P.idx x) := by
  have := a.k4
  rw [chosen,if_neg (by omega),if_neg (by omega)]

lemma mid_row (x : ℕ) : P.chosen x (a.k-1)=P.y x := by
  have := a.k4; rw [chosen,if_neg (by omega),if_pos rfl]

lemma last_row (x : ℕ) : P.chosen x a.k=P.z x := if_pos rfl

lemma reserved {x j : ℕ} (hx : x ∈ D.X) (hj : 1 ≤ j) (jk : j < a.k) :
    0 < P.chosen x j ∧ P.chosen x j ∈ D.block := by
  by_cases e : j=a.k-1
  · subst j
    have y := mem_out P.first hx
    rw [P.mid_row]
    exact ⟨lt_of_le_of_lt (Nat.zero_le a.U) (D.yr _ y).1,mem_union_right _ y⟩
  · have u := mem_out P.index hx
    rw [P.first_row (by omega)]
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (a.slot_at hj (mem_Icc.mp u).1 (mem_Icc.mp u).2).1,
      mem_union_left _ (a.slot_hole hj (by omega) u)⟩

lemma covering {x j : ℕ} (hx : x ∈ D.X) (hj : 1 ≤ j) (jk : j ≤ a.k) :
    P.chosen x j ∈ Ioc 0 (2*a.F) ∧ P.chosen x j ∈ D.selected := by
  have lt := a.highZ
  have b := a.below
  rcases lt_or_eq_of_le jk with h|rfl
  · have ⟨p,r⟩ := P.reserved hx hj h
    have q := (D.block_small r).2
    exact ⟨mem_Ioc.mpr ⟨p,by omega⟩,mem_union_left _ r⟩
  · have g := mem_out P.last hx
    have z := D.zr _ g
    rw [P.last_row]
    exact ⟨mem_Ioc.mpr (by omega),mem_union_right _ g⟩

lemma early_inj {x d i j : ℕ} (hx : x ∈ D.X) (hd : d ∈ D.X)
    (hi : 1 ≤ i) (ik : i < a.k) (hj : 1 ≤ j) (jk : j < a.k)
    (eq : P.chosen x i = P.chosen d j) : x=d ∧ i=j := by
  have u := mem_out P.index hx
  have v := mem_out P.index hd
  by_cases ee : i=a.k-1
  · rw [ee,P.mid_row] at eq
    by_cases f : j=a.k-1
    · rw [f,P.mid_row] at eq
      exact ⟨eq_image_inj P.first (D.cardX.trans D.cardY.symm) hx hd eq,ee.trans f.symm⟩
    · have w := (a.short_holes (a.slot_hole hj (by omega) v)).2
      have t := (D.yr _ (mem_out P.first hx)).1
      rw [P.first_row (by omega)] at eq; omega
  rw [P.first_row (by omega)] at eq
  by_cases f : j=a.k-1
  · have w := (a.short_holes (a.slot_hole hi (by omega) u)).2
    have t := (D.yr _ (mem_out P.first hd)).1
    rw [f,P.mid_row] at eq; omega
  rw [P.first_row (by omega)] at eq
  obtain ⟨j1,d1⟩ := a.slot_inj hi hj u v eq
  exact ⟨eq_image_inj P.index (by simp [D.cardX,Nat.card_Icc]) hx hd d1,j1⟩

theorem chosen_inj {x d i j : ℕ} (hx : x ∈ D.X) (hd : d ∈ D.X)
    (hi : 1 ≤ i) (ik : i ≤ a.k) (hj : 1 ≤ j) (jk : j ≤ a.k)
    (eq : P.chosen x i = P.chosen d j) : x=d ∧ i=j := by
  have f0 := a.highW
  rcases lt_or_eq_of_le ik with a1|a1 <;> rcases lt_or_eq_of_le jk with a2|a2
  · exact P.early_inj hx hd hi a1 hj a2 eq
  · have u := (D.block_small (P.reserved hx hi a1).2).2
    have v := (D.zr _ (mem_out P.last hd)).1
    rw [a2,P.last_row] at eq; omega
  · have u := (D.block_small (P.reserved hd hj a2).2).2
    have v := (D.zr _ (mem_out P.last hx)).1
    rw [a1,P.last_row] at eq; omega
  · rw [a1,a2,P.last_row,P.last_row] at eq
    exact ⟨eq_image_inj P.last (D.cardX.trans D.cardZ.symm) hx hd eq,a1.trans a2.symm⟩

theorem chosen_onto {t : ℕ} (h : t ∈ D.selected) :
    ∃ x ∈ D.X, ∃ j, 1 ≤ j ∧ j ≤ a.k ∧ P.chosen x j=t := by
  have k := a.k4
  rcases mem_union.mp h with b|z
  · rcases mem_union.mp b with u|y
    · obtain ⟨i,hi,j,j1,jk,q⟩ := a.holes_onto u
      rw [←P.index] at hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact ⟨x,hx,j,j1,by omega,(P.first_row jk).trans q⟩
    · rw [←P.first] at y
      obtain ⟨x,hx,rfl⟩ := mem_image.mp y
      exact ⟨x,hx,a.k-1,by omega,by omega,P.mid_row _⟩
  · rw [←P.last] at z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp z
    exact ⟨x,hx,a.k,by omega,le_rfl,P.last_row _⟩

lemma chosen_safe (h : P.Exact) {d j : ℕ} (hd : d ∈ D.X) (j1 : 1 ≤ j) (jk : j ≤ a.k) :
    (if j=1 then 0 else P.chosen d (j-1)) < P.chosen d j ∧
    P.chosen d j ≤ (if j=1 then 0 else P.chosen d (j-1))+d := by
  have k := a.k4
  have x := (D.xr _ hd).1
  have ⟨lo,hi⟩ := mem_Icc.mp (mem_out P.index hd)
  by_cases b : j=1
  · subst j
    rw [if_pos rfl,P.first_row (by omega)]
    have q := a.slot_at (j:=1) le_rfl lo hi
    omega
  rw [if_neg b]
  by_cases f : j=a.k
  · rw [f,P.last_row,P.mid_row,←h _ hd]
    omega
  by_cases g : j=a.k-1
  · rw [g,P.mid_row,show a.k-1-1=a.k-2 by omega,P.first_row le_rfl]
    have q := a.slot_at (j:=a.k-2) (by omega) lo hi
    have y := D.yr _ (mem_out P.first hd)
    have u := a.middle
    have t := a.land
    omega
  rw [P.first_row (by omega),P.first_row (by omega)]
  have s := Nat.mul_le_mul_right a.C (show 1 ≤ j-1 by omega)
  have step : j*a.C=(j-1)*a.C+a.C := by
    rw [←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel j1]
  have := a.blk
  unfold Scale.puncture; omega

#print axioms chosen_onto
#print axioms chosen_inj
#print axioms chosen_safe
end Plan
end MultiVisit
