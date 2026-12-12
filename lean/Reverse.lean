import Rigid
namespace MultiVisit.Data
open Finset
variable {a : Scale} (s : Data a) {T : Times}

def zone := Ioc (4*a.R) (4*a.R+30*a.m)
def difference := zone (a:=a) \ s.Z
def barrier (i : ℕ) : Visit := if i%2 = 0 then (i/2,2) else (i,1)
def lifted (T : Times) := s.difference.image (fun i => T (barrier i))

theorem zone_Z : s.Z ⊆ zone (a:=a) :=
  fun i h => mem_Ioc.mpr ⟨(s.zr i h).1,(s.zr i h).2.1⟩

theorem barrier_info {i : ℕ} (h : i ∈ s.difference) :
    barrier i ∈ visits s.jobs a.k ∧ due (barrier i) = i ∧ (barrier i).2 < a.k := by
  obtain ⟨m,z⟩ := mem_sdiff.mp h
  rw [zone,mem_Ioc] at m
  have k := a.k4
  have u := a.after
  have g := a.lowW
  unfold barrier
  split
  next e =>
    have w : i/2 ∈ s.core := s.cores.mpr
      ⟨by omega,by omega,fun b => by have := s.block_small b; omega⟩
    have j : i/2 ∈ s.jobs := s.files.mpr (.inr (.inr (.inl w)))
    exact ⟨in_visits.mpr ⟨j,by omega,by omega⟩,by simp only [due]; omega,by simpa using
      (show 2<a.k by omega)⟩
  next e =>
    have w : i ∈ s.extra := by
      refine s.extras.mpr ⟨m.1,by omega,z,fun b => ?_⟩
      obtain ⟨d,hd,n⟩ := shield_mem.mp b
      have := (s.cores.mp hd).1
      have t := third_info (d:=d) (by omega)
      omega
    have j : i ∈ s.jobs := s.files.mpr (.inr (.inr (.inr w)))
    exact ⟨in_visits.mpr ⟨j,le_rfl,by omega⟩,by simp [due],by simpa using
      (show 1<a.k by omega)⟩

theorem barrier_time (w : Schedule s.jobs a.k T) {i : ℕ} (h : i ∈ s.difference) :
    4*a.R < T (barrier i) ∧ T (barrier i) ≤ i := by
  obtain ⟨m,e,_⟩ := s.barrier_info h
  have r := (mem_Ioc.mp (mem_sdiff.mp h).1).1
  exact ⟨w.after (s.tight_cut (Or.inl rfl)) m (e.symm ▸ r), (w.bound m).2.trans_eq e⟩

theorem lifted_inj (w : Schedule s.jobs a.k T) : Set.InjOn (fun i => T (barrier i)) ↑s.difference := by
  intro i hi j hj eq
  obtain ⟨u,e,_⟩ := s.barrier_info hi
  obtain ⟨v,f,_⟩ := s.barrier_info hj
  exact e.symm.trans ((congrArg due (w.inj u v eq)).trans f)

theorem lifted_total (w : Schedule s.jobs a.k T) :
    total (s.lifted T) ≤ total s.difference ∧ (total (s.lifted T) = total s.difference → s.lifted T = s.difference) := by
  have le : ∀ i ∈ s.difference, T (barrier i) ≤ i := fun _ h => (s.barrier_time w h).2
  have eq : total (s.lifted T) = ∑ i ∈ s.difference, T (barrier i) := total_image (s.lifted_inj w)
  rw [eq]
  refine ⟨sum_le_sum le,fun e => ?_⟩
  have all := (sum_eq_sum_iff_of_le le).mp e
  exact eq_of_subset_of_card_le (by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (all j hj).symm ▸ hj) (by rw [lifted, card_image_iff.mpr (s.lifted_inj w)])

theorem lifted_disjoint (w : Schedule s.jobs a.k T) : Disjoint (s.lifted T) (s.Last T) := by
  apply disjoint_left.mpr
  intro i h b
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,e⟩ := mem_image.mp b
  obtain ⟨d,_,z⟩ := s.barrier_info hj
  have l : (barrier j).2 = a.k := congrArg Prod.snd
    (w.inj d ((in_visits (j:=a.k)).mpr ⟨s.X_job hx,by have := a.k4; omega,le_rfl⟩) e.symm)
  omega



theorem zone_bound (w : Schedule s.jobs a.k T) :
    total (zone (a:=a)) ≤ total (s.lifted T ∪ s.Last T) ∧
    (total (zone (a:=a)) = total (s.lifted T ∪ s.Last T) → (zone (a:=a)) = s.lifted T ∪ s.Last T) := by
  apply lower_total (n:=4*a.R+30*a.m)
  · rw [card_union_of_disjoint (s.lifted_disjoint w), lifted, Last,
        card_image_iff.mpr (s.lifted_inj w), card_image_iff.mpr (s.xinj w (by have := a.k4; omega)),
        difference, card_sdiff_of_subset s.zone_Z, s.cardZ, s.cardX, zone, Nat.card_Ioc]
    have := a.m4; omega
  · exact fun _ h _ => (mem_Ioc.mp h).2
  · intro i e h
    apply lt_of_not_ge
    intro z
    apply h
    apply mem_Ioc.mpr
    refine ⟨?_,z⟩
    rcases mem_union.mp e with k|k
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp k
      exact (s.barrier_time w hj).1
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp k
      exact s.last_after w hj

theorem Last_total (w : Schedule s.jobs a.k T) :
    total s.Z ≤ total (s.Last T) ∧ (total s.Z = total (s.Last T) → s.Last T = s.Z) := by
  obtain ⟨lb,e⟩ := s.zone_bound w
  obtain ⟨ub,h⟩ := s.lifted_total w
  have z : total s.difference + total s.Z = total (zone (a:=a)) :=
    sum_sdiff (f:=fun i => i) s.zone_Z
  have u := total_union (s.lifted_disjoint w)
  refine ⟨by omega, fun q => ?_⟩
  have b := e (by omega)
  have c := h (by omega)
  have d := s.lifted_disjoint w
  rw [c,difference] at d b
  apply eq_of_subset_of_card_le
  · intro i hi
    have m : i ∈ (zone (a:=a)) := by rw [b]; exact mem_union_right _ hi
    by_contra no
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨m,no⟩) hi
  · rw [Last,card_image_iff.mpr (s.xinj w (by have := a.k4; omega)),s.cardZ,s.cardX]

theorem reverse (w : Schedule s.jobs a.k T) : Matches s.X s.Y s.Z := by
  obtain ⟨qle,qe⟩ := s.Q_total w
  obtain ⟨rle,re⟩ := s.Last_total w
  have bal := s.balance
  have iq : total (s.Q T) = ∑ i ∈ s.X, T (i,a.k-1) := total_image (s.xinj w (by have := a.k4; omega))
  have ir : total (s.Last T) = ∑ i ∈ s.X, T (i,a.k) := total_image (s.xinj w (by have := a.k4; omega))
  have point : ∀ i ∈ s.X, T (i,a.k) ≤ i + T (i,a.k-1) := by
    intro i h
    have k := a.k4
    have b := (w.gap i (s.X_job h) a.k (by omega) le_rfl).2
    rw [if_neg (by omega)] at b
    omega
  have chain := sum_le_sum point
  rw [sum_add_distrib, ← iq, ← ir] at chain
  change total (s.Last T) ≤ total s.X + total (s.Q T) at chain
  refine ⟨fun i => T (i,a.k-1), fun i => T (i,a.k), qe (by omega), re (by omega), ?_⟩
  have eq : (∑ i ∈ s.X, T (i,a.k)) = ∑ i ∈ s.X, (i + T (i,a.k-1)) := by
    rw [sum_add_distrib,← ir,← iq]
    change total (s.Last T) = total s.X + total (s.Q T)
    omega
  exact fun i h => ((sum_eq_sum_iff_of_le point).mp eq i h).symm

theorem reduction : Feasible s.jobs a.k ↔ Matches s.X s.Y s.Z :=
  ⟨fun ⟨_,h⟩ => s.reverse h, forward⟩


#print axioms barrier_info
#print axioms Last_total
#print axioms reduction
end MultiVisit.Data
