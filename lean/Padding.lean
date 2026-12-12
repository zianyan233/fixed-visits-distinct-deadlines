import Reverse

/-! Padding and reflecting a numerical matching instance, preserving all triples. -/
namespace MultiVisit
open Finset

theorem combine {A B C P S : NSet} (dis : Disjoint A P) (e : Matches A B C)
    (k : Matches P P S) : Matches (A ∪ P) (B ∪ P) (C ∪ S) := by
  obtain ⟨y,z,hy,hz,h⟩ := e
  obtain ⟨u,v,hu,hv,w⟩ := k
  let l := fun x => if x ∈ A then y x else u x
  let r := fun x => if x ∈ A then z x else v x
  have la : A.image l = B := (image_congr (fun i hi => if_pos hi)).trans hy
  have ra : A.image r = C := (image_congr (fun i hi => if_pos hi)).trans hz
  have lp : P.image l = P :=
    (image_congr (fun i hi => if_neg (disjoint_right.mp dis hi))).trans hu
  have rp : P.image r = S :=
    (image_congr (fun i hi => if_neg (disjoint_right.mp dis hi))).trans hv
  refine ⟨l,r,by rw [image_union,la,lp],by rw [image_union,ra,rp],?_⟩
  intro x hx
  rcases mem_union.mp hx with hA|hP
  · simpa [l,r,hA] using h x hA
  · simpa [l,r,disjoint_right.mp dis hP] using w x hP

theorem restrict_matches {A B C A' B' C' : NSet} (ab : A.card = B.card)
    (ac : A.card = C.card) (ab' : A'.card = B'.card) (sub : A ⊆ A') (subC : C ⊆ C')
    (low : ∀ a ∈ A', ∀ b ∈ B', a+b ∈ C → a ∈ A ∧ b ∈ B)
    (m : Matches A' B' C') : Matches A B C := by
  obtain ⟨y,z,hy,hz,w⟩ := m
  have ec : A.image z = C := by
    symm
    apply eq_of_subset_of_card_le
    · intro c hc
      have g := subC hc
      rw [← hz] at g
      obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      have v := low i hi (y i) (mem_out hy hi) (by rwa [w i hi])
      exact mem_image.mpr ⟨i,v.1,rfl⟩
    · exact card_image_le.trans ac.le
  have eb : A.image y = B := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact (low i (sub hi) (y i) (mem_out hy (sub hi))
        (by rw [w i (sub hi)]; exact mem_out ec hi)).2
    · rw [card_image_iff.mpr ((eq_image_inj hy ab').mono (show (A : Set ℕ) ⊆ ↑A' from sub)), ab]
  exact ⟨y,z,eb,ec,fun x h => w x (sub h)⟩

theorem transport {A B C : NSet} {f g h u v w : ℕ → ℕ}
    (fa : ∀ i ∈ A, u (f i) = i) (gb : ∀ i ∈ B, v (g i) = i)
    (hc : ∀ i ∈ C, w (h i) = i)
    (compatible : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, f i + g j = h k ↔ i + j = k) :
    Matches (A.image f) (B.image g) (C.image h) ↔ Matches A B C := by
  constructor
  · rintro ⟨y,z,hy,hz,e⟩
    refine ⟨fun i => v (y (f i)),fun i => w (z (f i)),?_,?_,?_⟩
    · have t := congrArg (image v) hy
      have a : (B.image g).image v = B := by
        rw [image_image]
        exact (image_congr (g:=id) gb).trans image_id
      rw [a,image_image,image_image] at t
      exact t
    · have t := congrArg (image w) hz
      have a : (C.image h).image w = C := by
        rw [image_image]
        exact (image_congr (g:=id) hc).trans image_id
      rw [a,image_image,image_image] at t
      exact t
    · intro i hi
      have a := mem_image_of_mem f hi
      obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_out hy a)
      obtain ⟨k,hk,ek⟩ := mem_image.mp (mem_out hz a)
      dsimp only
      rw [← ej, ← ek,gb j hj,hc k hk]
      exact (compatible i hi j hj k hk).mp (by rw [ej,ek,e _ a])
  · rintro ⟨y,z,hy,hz,e⟩
    refine ⟨fun i => g (y (u i)),fun i => h (z (u i)),?_,?_,?_⟩
    · rw [← hy,image_image,image_image]
      exact image_congr (fun i hi => by simp only [Function.comp_apply,fa i hi])
    · rw [← hz,image_image,image_image]
      exact image_congr (fun i hi => by simp only [Function.comp_apply,fa i hi])
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      dsimp only
      rw [fa i hi]
      exact (compatible i hi _ (mem_out hy hi) _ (mem_out hz hi)).mpr (e _ hi)

theorem sep {A B : NSet} (t : ℕ) (l : ∀ d ∈ A, d ≤ t) (r : ∀ d ∈ B, t < d) :
    Disjoint A B := disjoint_left.mpr fun d ha hb => not_lt_of_ge (l d ha) (r d hb)

structure Input where
  L : ℕ
  pos : 0 < L
  A : NSet
  B : NSet
  C : NSet
  ca : A.card = B.card
  cc : A.card = C.card
  ba : ∀ x ∈ A, 0 < x ∧ x ≤ L
  bb : ∀ x ∈ B, 0 < x ∧ x ≤ L
  bc : ∀ x ∈ C, 0 < x ∧ x ≤ L
  balance : total A + total B = total C

structure Source extends Input where
  k : ℕ
  hk : 4 ≤ k

namespace Source
variable (s : Source)

def level := build s.k s.L s.hk s.pos
def m := s.k*s.L
theorem grow : 4*s.L ≤ s.m := Nat.mul_le_mul_right s.L s.hk
def pad := Ioc (2*s.L) (2*s.L + s.m - s.A.card)
def twice := s.pad.image (fun j => j+j)
def left := s.A ∪ s.pad
def right := s.B ∪ s.pad
def goal := s.C ∪ s.twice

theorem small : s.A.card ≤ s.L := by
  have w : s.A ⊆ Ioc 0 s.L := fun i h => mem_Ioc.mpr (s.ba i h)
  have := card_le_card w
  rw [Nat.card_Ioc, Nat.sub_zero] at this
  exact this

theorem cp : s.pad.card = s.m - s.A.card := by
  have := s.small; have := s.grow
  rw [pad,Nat.card_Ioc]
  omega

theorem ct : s.twice.card = s.pad.card := by
  apply card_image_iff.mpr
  intro x _ y _ e; dsimp only at e; omega

theorem da : Disjoint s.A s.pad := sep s.L (fun i h => (s.ba i h).2)
  (fun i h => by have := mem_Ioc.mp h; omega)

theorem db : Disjoint s.B s.pad := sep s.L (fun i h => (s.bb i h).2)
  (fun i h => by have := mem_Ioc.mp h; omega)

theorem dc : Disjoint s.C s.twice := by
  apply sep s.L (fun i h => (s.bc i h).2)
  intro i h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  have := mem_Ioc.mp m; omega

theorem cl : s.left.card = s.m := by
  have := s.small; have := s.grow
  rw [left,card_union_of_disjoint s.da, s.cp]
  omega

theorem cr : s.right.card = s.m := by
  have := s.small; have := s.grow
  rw [right,card_union_of_disjoint s.db, s.cp, ← s.ca]
  omega

theorem cg : s.goal.card = s.m := by
  have := s.small; have := s.grow
  rw [goal,card_union_of_disjoint s.dc,s.ct,s.cp,← s.cc]
  omega

theorem bounds_left {i : ℕ} (h : i ∈ s.left) : 0 < i ∧ i ≤ 2*s.m := by
  have := s.grow
  rcases mem_union.mp h with e|e
  · have := s.ba i e; omega
  · have := mem_Ioc.mp e; omega

theorem bounds_right {i : ℕ} (h : i ∈ s.right) : 0 < i ∧ i ≤ 2*s.m := by
  have := s.grow
  rcases mem_union.mp h with e|e
  · have := s.bb i e; omega
  · have := mem_Ioc.mp e; omega

theorem bounds_goal {i : ℕ} (h : i ∈ s.goal) : 0 < i ∧ i ≤ 4*s.m := by
  have := s.grow
  rcases mem_union.mp h with e|e
  · have := s.bc i e; omega
  · obtain ⟨j,m,rfl⟩ := mem_image.mp e
    have := mem_Ioc.mp m; omega

theorem total_pad : total s.left + total s.right = total s.goal := by
  have w : total s.twice = total s.pad + total s.pad := by
    have e : Set.InjOn (fun i : ℕ => i+i) ↑s.pad := card_image_iff.mp s.ct
    rw [twice,total_image e,sum_add_distrib]
    rfl
  rw [left,right,goal,total_union s.da,total_union s.db,total_union s.dc,w]
  have := s.balance
  omega

theorem pad_equiv : Matches s.left s.right s.goal ↔ Matches s.A s.B s.C := by
  constructor
  · apply restrict_matches s.ca s.cc (s.cl.trans s.cr.symm)
      (subset_union_left (s₂:=s.pad)) (subset_union_left (s₂:=s.twice))
    intro a ha b hb h
    have := s.bc _ h
    constructor
    · rcases mem_union.mp ha with e|e
      · exact e
      · have := mem_Ioc.mp e; omega
    · rcases mem_union.mp hb with e|e
      · exact e
      · have := mem_Ioc.mp e; omega
  · intro e
    exact combine s.da e ⟨id,fun j => j+j,image_id,rfl,fun _ _ => rfl⟩

end Source

#print axioms Source.pad_equiv
#print axioms Source.total_pad
#print axioms transport
end MultiVisit
