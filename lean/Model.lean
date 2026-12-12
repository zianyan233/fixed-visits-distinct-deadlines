import Rotate
import Mathlib.Data.Fintype.EquivFin

namespace MultiVisit
open Finset
def Matches (X Y Z : NSet) : Prop :=
  ∃ y z : ℕ → ℕ, X.image y = Y ∧ X.image z = Z ∧ ∀ x ∈ X, x + y x = z x

def total (A : NSet) := ∑ x ∈ A, x

theorem eq_image_inj {A B : NSet} {f : ℕ → ℕ} (e : A.image f = B)
    (c : A.card = B.card) : Set.InjOn f ↑A :=
  card_image_iff.mp (by rw [e, c])

theorem mem_out {A B : NSet} {f : ℕ → ℕ} (e : A.image f = B)
    {x : ℕ} (h : x ∈ A) : f x ∈ B := e ▸ mem_image_of_mem f h

theorem image_exists {A B : NSet} (eq : A.card = B.card) : ∃ f : ℕ → ℕ, A.image f = B := by
  let e := equivOfCardEq eq
  let f := fun i => if h : i ∈ A then (e ⟨i,h⟩).val else 0
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨i,h,rfl⟩ := mem_image.mp ht
    simp [f,h]
  · apply card_le_card
    intro t ht
    obtain ⟨⟨i,h⟩,w⟩ := e.surjective ⟨t,ht⟩
    exact mem_image.mpr ⟨i,h,by simp [f,h,w]⟩

theorem total_image {A : NSet} {f : ℕ → ℕ} (h : Set.InjOn f ↑A) :
    total (A.image f) = ∑ x ∈ A, f x := sum_image h

theorem total_union {A B : NSet} (d : Disjoint A B) :
    total (A ∪ B) = total A + total B := sum_union d

theorem lower_total {A B : NSet} {n : ℕ} (c : A.card = B.card)
    (l : ∀ x ∈ A, x ∉ B → x ≤ n) (r : ∀ x ∈ B, x ∉ A → n < x) :
    total A ≤ total B ∧ (total A = total B → A = B) := by
  by_cases e : A = B
  · rw [e]; exact ⟨le_rfl, fun _ => rfl⟩
  have nempty : (B \ A).Nonempty := by
    by_contra h
    have w : B ⊆ A := by
      intro i hi
      by_contra p
      exact h ⟨i, mem_sdiff.mpr ⟨hi,p⟩⟩
    exact e (eq_of_subset_of_card_le w c.le).symm
  have splitA : total (A \ B) + total (A ∩ B) = total A := by
    simpa [total, sdiff_inter_self_right] using
      (sum_sdiff (f:=fun t : ℕ => t) (inter_subset_left (s₁:=A) (s₂:=B)))
  have splitB : total (B \ A) + total (A ∩ B) = total B := by
    simpa [total, sdiff_inter_self_left] using
      (sum_sdiff (f:=fun t : ℕ => t) (inter_subset_right (s₁:=A) (s₂:=B)))
  have size : (A \ B).card = (B \ A).card := by
    rw [card_sdiff, card_sdiff, inter_comm, c]
  have left : total (A \ B) ≤ ∑ _i ∈ A \ B, n := sum_le_sum fun i h =>
    l i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have right : (∑ _i ∈ B \ A, n) < total (B \ A) := sum_lt_sum_of_nonempty nempty fun i h =>
    r i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  rw [sum_const, size] at left
  rw [sum_const] at right
  omega


structure Data (a : Scale) where
  X : NSet
  Y : NSet
  Z : NSet
  cardX : X.card=a.m
  cardY : Y.card=a.m
  cardZ : Z.card=a.m
  xr : ∀ x ∈ X, a.C < x ∧ x ≤ a.C+36*a.m
  yr : ∀ y ∈ Y, a.U < y ∧ y ≤ a.U+30*a.m ∧ y%6=0
  zr : ∀ z ∈ Z, 4*a.R < z ∧ z ≤ 4*a.R+30*a.m ∧ z%2=1
  balance : total X+total Y=total Z

def third (d : ℕ) := 3*d-1 + d%2

theorem third_info {d : ℕ} (p : 0 < d) :
    third d ≤ 3*d ∧ 3*d ≤ third d+1 ∧ third d%2=1 ∧
    (third d = 3*d ∨ third d+1=3*d ∧ 3*d%6=0) := by unfold third; omega

theorem third_up {d f : ℕ} (h : third d=third f) (p : 0 < d) (q : 0 < f) : d=f := by
  have x := third_info p; have y := third_info q; omega

namespace Data
variable {a : Scale} (D : Data a)
def block := a.holes ∪ D.Y
def core := Ioc (2*a.R) (4*a.R) \ D.block
def shield (A : NSet) := A.image (fun t => 2*t) ∪ A.image third
def extra := Ioc (4*a.R) (2*a.F) \ (D.Z ∪ shield D.core)
def jobs := (a.small ∪ D.X) ∪ (D.core ∪ D.extra)
def selected := D.block ∪ D.Z

lemma files {d : ℕ} : d ∈ D.jobs ↔ d ∈ a.small ∨ d ∈ D.X ∨ d ∈ D.core ∨ d ∈ D.extra := by
  simp only [jobs,mem_union,or_assoc]

lemma cores {d : ℕ} : d ∈ D.core ↔ 2*a.R < d ∧ d ≤ 4*a.R ∧ d ∉ D.block := by
  simp only [core,mem_sdiff,mem_Ioc,and_assoc]

lemma extras {d : ℕ} : d ∈ D.extra ↔ 4*a.R < d ∧ d ≤ 2*a.F ∧ d ∉ D.Z ∧ d ∉ shield D.core := by
  simp only [extra,mem_sdiff,mem_Ioc,mem_union,not_or,and_assoc]

lemma shield_mem {A : NSet} {d : ℕ} : d ∈ shield A ↔ ∃ u ∈ A, d = 2*u ∨ d=third u := by
  simp only [shield,mem_union,mem_image]
  constructor
  · rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩)
    · exact ⟨x,h,Or.inl rfl⟩
    · exact ⟨x,h,Or.inr rfl⟩
  · rintro ⟨x,h,rfl|rfl⟩
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨x,h,rfl⟩

lemma block_small {d : ℕ} (b : d ∈ D.block) :
    (d ≤ 2*a.R ∨ 2*a.R+15*a.m < d) ∧ d ≤ a.F := by
  have u := a.below
  rcases mem_union.mp b with h|y
  · have := a.short_holes h; omega
  · have g := D.yr d y
    have v := a.late
    omega

lemma F_top : a.F < 4*a.R := by have := a.highW; omega

lemma extra_odd {d : ℕ} (e : d ∈ D.extra) (u : d ≤ 4*a.R + 30*a.m) : d%2=1 := by
  obtain ⟨p,_,_,b⟩ := D.extras.mp e
  by_contra no
  have f := a.highZ
  have bv := a.below
  have h := a.highW
  have inside : d/2 ∈ D.core := D.cores.mpr
    ⟨by omega,by omega,fun w => by have := D.block_small w; omega⟩
  exact b (shield_mem.mpr ⟨d/2,inside,Or.inl (by omega)⟩)

lemma blocked_size : (shield D.block).card ≤ 2*(a.k*a.m) := by
  have le := (card_union_le a.holes D.Y).trans (Nat.add_le_add a.holes_size D.cardY.le)
  have b : D.block.card ≤ a.k*a.m := by
    have h : (a.k-2+1)*a.m ≤ a.k*a.m :=
      Nat.mul_le_mul_right _ (by have := a.k4; omega)
    rw [add_mul,one_mul] at h
    exact le.trans h
  apply (card_union_le _ _).trans
  have d1 : (D.block.image (fun t => 2*t)).card ≤ a.k*a.m := card_image_le.trans b
  have d2 : (D.block.image third).card ≤ a.k*a.m := card_image_le.trans b
  omega

lemma abnormal {d : ℕ} (hd : d ∈ D.extra) (h : ¬regular a.R d) : d ∈ shield D.block := by
  obtain ⟨l,u,_,o⟩ := D.extras.mp hd
  have c := a.highW
  have p := a.evenW
  have hit : ∃ x, 2*a.R < x ∧ x ≤ 4*a.R ∧ (d=2*x ∨ d=third x) := by
    unfold regular at h
    by_cases even : d%2 = 0
    · exact ⟨d/2,by omega,by omega,Or.inl (by omega)⟩
    · exact ⟨(d+2)/3,by omega,by omega,Or.inr (by
        unfold third
        rcases (show d%6=3 ∨ d%6=5 by omega) with z|z
        · rw [show (d+2)/3=2*(d/6)+1 by omega]; omega
        · rw [show (d+2)/3=2*(d/6)+2 by omega]; omega)⟩
  obtain ⟨x,v,w,g⟩ := hit
  by_cases b : x ∈ D.block
  · exact shield_mem.mpr ⟨x,b,g⟩
  · exact False.elim (o (shield_mem.mpr ⟨x,D.cores.mpr ⟨v,w,b⟩,g⟩))

lemma small_due {d j : ℕ} (hd : d ∈ a.small) (hj : j ≤ a.k) : j*d ≤ 4*a.R :=
  (Nat.mul_le_mul hj ((a.small_at.mp hd).2.trans a.endP)).trans_eq a.span

lemma x_due {x j : ℕ} (hx : x ∈ D.X) (hj : j ≤ a.k) : j*x ≤ 2*a.U :=
  (Nat.mul_le_mul hj (D.xr x hx).2).trans a.highX

lemma early_x {x j : ℕ} (hx : x ∈ D.X) (hj : j < a.k) : j*x ≤ a.F :=
  (Nat.mul_le_mul (by omega : j ≤ a.k-1) (D.xr x hx).2).trans a.pen

lemma last_x {x : ℕ} (hx : x ∈ D.X) : 4*a.R < a.k*x :=
  a.span.symm ▸ Nat.mul_lt_mul_of_pos_left (D.xr x hx).1 (by have := a.k4; omega)

lemma task_bounds {d : ℕ} (hd : d ∈ D.jobs) : a.S < d ∧ d ≤ 2*a.F := by
  have v := a.short; have l := a.lowW; have u := a.after
  rcases D.files.mp hd with p|x|y|z
  · have := a.small_at.mp p; omega
  · have := D.xr d x; omega
  · have := D.cores.mp y; omega
  · have := D.extras.mp z; omega

theorem blueprint : Blueprint (rest D.jobs a.k (2*a.F)) a.R a.k (2*a.F) (shield D.block) := by
  refine ⟨a.Rpos,a.lowW,a.highW,a.evenW,?_,?_,?_⟩
  · have z := D.blocked_size; have := a.margin; omega
  · have z := D.blocked_size; have := a.start; omega
  intro d j hv
  obtain ⟨v,c⟩ := mem_filter.mp hv
  obtain ⟨hd,hj,jk⟩ := in_visits.mp v
  change 2*a.F < j*d at c
  have ⟨_,hi⟩ := D.task_bounds hd
  have k2 : 2 ≤ j := by
    by_contra! e
    rw [show j=1 by omega,one_mul] at c; omega
  have f := a.highW
  have w := a.lowW
  have b := a.below
  rcases D.files.mp hd with p|x|y|z
  · have := small_due p jk; omega
  · have := D.x_due x jk; omega
  · obtain ⟨lo,up,_⟩ := D.cores.mp y
    exact ⟨lo,by omega,k2,jk,by rw [fixed_D up]; exact c,Or.inl (Or.inl up)⟩
  · obtain ⟨lo,up,_⟩ := D.extras.mp z
    refine ⟨by omega,by omega,k2,jk,lt_trans f (late_clock lo k2),?_⟩
    exact or_iff_not_imp_left.mpr (D.abnormal z)

#print axioms abnormal
#print axioms blueprint
end Data
end MultiVisit
