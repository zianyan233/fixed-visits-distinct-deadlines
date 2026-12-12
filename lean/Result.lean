import Reflect

namespace MultiVisit.Data
open Finset

variable {a : Scale} (s : Data a)

theorem size_formula : s.jobs.card = a.S+a.m+s.core.card+s.extra.card := by
  have ps : Disjoint a.small s.X := sep a.C
    (fun _ h => (a.small_at.mp h).2.trans a.endP) (fun _ h => (s.xr _ h).1)
  have de : Disjoint s.core s.extra := sep (4*a.R)
    (fun _ h => (s.cores.mp h).2.1) (fun _ h => (s.extras.mp h).1)
  have dd : Disjoint (a.small ∪ s.X) (s.core ∪ s.extra) := by
    apply sep (2*a.R)
    · intro i hi
      have := a.after
      rcases mem_union.mp hi with h|h
      · have := a.endP; have := a.small_at.mp h; omega
      · have := s.xr _ h; omega
    · intro i hi
      have m : s.Late i := mem_union.mp hi
      exact m.hi
  rw [jobs,card_union_of_disjoint dd,card_union_of_disjoint ps,
    card_union_of_disjoint de,s.cardX,Scale.small,Nat.card_Ioc]
  omega

theorem core_sizes : 2*a.R ≤ s.core.card+a.k*a.m ∧ s.core.card ≤ 2*a.R := by
  have c := (card_union_le a.holes s.Y).trans (Nat.add_le_add a.holes_size s.cardY.le)
  have b : s.block.card ≤ a.k*a.m := by
    have h : (a.k-2+1)*a.m ≤ a.k*a.m :=
      Nat.mul_le_mul_right _ (by have := a.k4; omega)
    rw [add_mul,one_mul] at h
    exact c.trans h
  have u : (Ioc (2*a.R) (4*a.R)).card ≤ s.core.card+s.block.card :=
    card_le_card_sdiff_add_card
  have v : s.core.card ≤ (Ioc (2*a.R) (4*a.R)).card := card_le_card sdiff_subset
  rw [Nat.card_Ioc] at u v
  omega

theorem extra_lower : 2*a.F ≤ 6*(s.extra.card+a.m) := by
  let l := (Ioc (2*a.R) (3*a.R)).image (fun i => 2*i-1)
  let r := (Ico a.R (2*a.F/6)).image (fun i => 6*i+1)
  have g := a.lowW
  have t := a.evenW
  have ja : Set.InjOn (fun i : ℕ => 2*i-1) ↑(Ioc (2*a.R) (3*a.R)) := by
    intro x hx y hy e
    have := mem_Ioc.mp hx; have := mem_Ioc.mp hy; dsimp at e; omega
  have jb : Set.InjOn (fun i : ℕ => 6*i+1) ↑(Ico a.R (2*a.F/6)) := by
    intro x _ y _ e; dsimp at e; omega
  have d : Disjoint l r := by
    apply sep (6*a.R)
    · intro i hi; obtain ⟨x,h,rfl⟩ := mem_image.mp hi; have := mem_Ioc.mp h; omega
    · intro i hi; obtain ⟨x,h,rfl⟩ := mem_image.mp hi; have := mem_Ico.mp h; omega
  have c : (l ∪ r).card = 2*a.F/6 := by
    rw [card_union_of_disjoint d]
    unfold l r
    rw [card_image_iff.mpr ja, card_image_iff.mpr jb,Nat.card_Ioc,Nat.card_Ico]; omega
  have u : (l ∪ r) \ s.Z ⊆ s.extra := by
    intro i hi
    obtain ⟨hr,v⟩ := mem_sdiff.mp hi
    have w : 4*a.R < i ∧ i ≤ 2*a.F ∧ i%2=1 ∧ (i ≤ 6*a.R ∨ i%6=1) := by
      rcases mem_union.mp hr with j|j
      · obtain ⟨x,h,rfl⟩ := mem_image.mp j; have := mem_Ioc.mp h; omega
      · obtain ⟨x,h,rfl⟩ := mem_image.mp j; have := mem_Ico.mp h; omega
    refine s.extras.mpr ⟨w.1,w.2.1,v,fun no => ?_⟩
    obtain ⟨j,hj,e⟩ := shield_mem.mp no
    have := (s.cores.mp hj).1
    unfold third at e
    omega
  have y := card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card u) s.cardZ.le)
  omega

theorem deadline_ceiling : 5*(2*a.F) < 12*s.jobs.card := by
  have b := s.core_sizes
  have z := s.extra_lower
  have x := a.wide
  rw [Nat.succ_mul] at x
  have f := a.highW
  rw [s.size_formula]
  omega

theorem extra_upper : s.extra.card ≤ a.F-2*a.R+2*(a.k*a.m) := by
  let o := (Ioc (2*a.R) a.F).image (fun i => 2*i-1)
  have h : s.extra ⊆ o ∪ shield s.block := by
    intro i hi
    obtain ⟨lo,up,_⟩ := s.extras.mp hi
    by_cases p : i%2=1
    · exact mem_union_left _ (mem_image.mpr ⟨(i+1)/2,mem_Ioc.mpr (by omega),by omega⟩)
    · exact mem_union_right _ (s.abnormal hi (by unfold regular; omega))
  have b : o.card ≤ a.F-2*a.R := card_image_le.trans (by rw [Nat.card_Ioc])
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add b s.blocked_size))

theorem deadline_floor (tight : a.F+50*(a.k*a.m)+a.S < 4*a.R) :
    s.jobs.card < 2*(a.k*a.S) := by
  have x := s.extra_upper
  have y := s.core_sizes
  have z := a.bridge
  have g := a.lowW
  have k := a.k4
  have m := a.m4
  have r := Nat.mul_le_mul_right a.m (show 1 ≤ a.k by omega)
  have t := Nat.mul_le_mul_right a.m (a.hp'.trans (Nat.sub_le _ _))
  rw [s.size_formula]
  omega
end MultiVisit.Data
namespace MultiVisit
open Finset
namespace Source
variable (s : Source)

theorem room : s.level.F+50*(s.level.k*s.level.m)+s.level.S < 4*s.level.R := by
  let a := s.level
  have p : 4*a.R=a.k*a.C := a.span.symm
  have q : a.F=(a.k-1)*(a.C+36*a.m) := rfl
  have r : a.C=3000*(a.k*a.m) := rfl
  have t := a.endP
  have u := Nat.mul_le_mul_right a.C (show 1 ≤ a.k by have := a.k4; omega)
  have v := Nat.mul_le_mul_right a.m (show 1 ≤ a.k by have := a.k4; omega)
  have b : a.F=(a.k-1)*a.C+36*((a.k-1)*a.m) := by rw [q]; ring
  have m := a.m4
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at b
  change a.F+50*(a.k*a.m)+a.S < 4*a.R
  omega

theorem deadline_properties :
    s.deadlines.card < 6000*(s.k*(s.k*(s.k*s.L))) ∧
    (∀ d ∈ s.deadlines, 0 < d ∧ s.deadlines.card < 2*(s.k*d) ∧ 5*d < 12*s.deadlines.card) := by
  let a := s.level
  have n : s.deadlines.card < 2*(a.k*a.S) := s.shape.deadline_floor s.room
  have q := a.bridge
  have p : a.R=750*(s.k*(s.k*(s.k*s.L))) := rfl
  have v : 5*(2*a.F) < 12*s.deadlines.card := s.shape.deadline_ceiling
  constructor
  · omega
  intro d hd
  have b : a.S < d ∧ d ≤ 2*a.F := s.shape.task_bounds hd
  have e : s.k=a.k := rfl
  have := Nat.mul_le_mul_left a.k b.1.le
  rw [e]
  omega

end Source

def kDeadlines (s : Input) (k : ℕ) (hk : 4 ≤ k) : NSet := (Source.mk s k hk).deadlines

theorem all_fixed (s : Input) (k : ℕ) (hk : 4 ≤ k) :
    let J := kDeadlines s k hk
    J.card < 6000*(k*(k*(k*s.L))) ∧
    (∀ d ∈ J, 0 < d ∧ J.card < 2*(k*d) ∧ 5*d < 12*J.card) ∧
    (Feasible J k ↔ Matches s.A s.B s.C) := by
  let x := Source.mk s k hk
  obtain ⟨n,g⟩ := x.deadline_properties
  exact ⟨n,g,x.aligned⟩

#print axioms Data.deadline_ceiling
#print axioms Source.deadline_properties
#print axioms all_fixed
end MultiVisit
