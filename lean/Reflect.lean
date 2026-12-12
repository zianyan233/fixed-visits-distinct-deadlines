import Padding
namespace MultiVisit
open Finset

def reflectNum (k x : ℕ) := k - 6*x
def unreflect (k t : ℕ) := (k - t)/6

theorem undo {k i : ℕ} (h : 6*i ≤ k) : unreflect k (reflectNum k i) = i := by
  unfold unreflect reflectNum; omega

theorem reflected_inj {k : ℕ} {A : NSet} (h : ∀ i ∈ A, 6*i ≤ k) :
    Set.InjOn (reflectNum k) ↑A := by
  intro i hi j hj e
  rw [← undo (h i hi),← undo (h j hj),e]

theorem reflected_sum {k : ℕ} {A : NSet} (h : ∀ i ∈ A, 6*i ≤ k) :
    total (A.image (reflectNum k)) + 6*total A = A.card*k := by
  rw [total_image (reflected_inj h),total,Finset.mul_sum,← sum_add_distrib]
  have z : (∑ i ∈ A, (reflectNum k i + 6*i)) = ∑ _i ∈ A, k := by
    apply sum_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (h i hi)
  rw [z,sum_const,smul_eq_mul]

namespace Source
variable (s : Source)
def A₀ := s.level.C+36*s.m+1
def B₀ := s.level.U+30*s.m
def C₀ := 4*s.level.R+30*s.m+1

theorem sum_levels : s.A₀+s.B₀=s.C₀ := by
  have b := s.level.middle
  have h := s.level.k4
  have p : s.level.U = (s.level.k-1)*s.level.C-36*s.level.m := rfl
  have q : (s.level.k-1)*s.level.C + s.level.C = 4*s.level.R := by
    rw [←s.level.span,Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right s.level.C (show 1 ≤ s.level.k by omega)
    omega
  have e : s.level.m=s.m := rfl
  unfold A₀ B₀ C₀
  omega

theorem max_left : ∀ i ∈ s.left, 6*i ≤ s.A₀ := by
  intro i h; have := s.bounds_left h; unfold A₀; omega
theorem max_right : ∀ i ∈ s.right, 6*i ≤ s.B₀ := by
  intro i h; have := s.bounds_right h; unfold B₀; omega
theorem max_goal : ∀ i ∈ s.goal, 6*i ≤ s.C₀ := by
  intro i h; have := s.bounds_goal h; unfold C₀; omega

def shape : Data s.level where
  X := s.left.image (reflectNum s.A₀)
  Y := s.right.image (reflectNum s.B₀)
  Z := s.goal.image (reflectNum s.C₀)
  cardX := (card_image_iff.mpr (reflected_inj s.max_left)).trans s.cl
  cardY := (card_image_iff.mpr (reflected_inj s.max_right)).trans s.cr
  cardZ := (card_image_iff.mpr (reflected_inj s.max_goal)).trans s.cg
  xr := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_left a
    have : s.level.m=s.m := rfl
    unfold reflectNum A₀
    omega
  yr := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_right a
    have : s.level.m=s.m := rfl
    have := s.level.evenU
    unfold reflectNum B₀
    omega
  zr := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_goal a
    have : s.level.m=s.m := rfl
    unfold reflectNum C₀
    omega
  balance := by
    have x := reflected_sum s.max_left
    have y := reflected_sum s.max_right
    have z := reflected_sum s.max_goal
    rw [s.cl] at x
    rw [s.cr] at y
    rw [s.cg,←s.sum_levels,Nat.mul_add,s.sum_levels] at z
    have := s.total_pad
    omega

theorem reflected_iff : Matches s.shape.X s.shape.Y s.shape.Z ↔ Matches s.A s.B s.C := by
  apply Iff.trans _ s.pad_equiv
  apply transport (f:=reflectNum s.A₀) (g:=reflectNum s.B₀)
    (h:=reflectNum s.C₀) (u:=unreflect s.A₀)
    (v:=unreflect s.B₀) (w:=unreflect s.C₀)
    (fun i e => undo (s.max_left i e))
    (fun i e => undo (s.max_right i e))
    (fun i e => undo (s.max_goal i e))
  intro i hi j hj k hk
  have := s.max_left i hi
  have := s.max_right j hj
  have := s.max_goal k hk
  have := s.sum_levels
  unfold reflectNum
  omega

def deadlines := s.shape.jobs

theorem aligned : Feasible s.deadlines s.k ↔ Matches s.A s.B s.C :=
  s.shape.reduction.trans s.reflected_iff

#print axioms reflected_iff
#print axioms aligned
end Source
end MultiVisit
