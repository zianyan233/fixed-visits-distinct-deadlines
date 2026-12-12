import Traffic
namespace MultiVisit
open Finset

abbrev Visit := ℕ × ℕ

def delay (R d : ℕ) : ℕ :=
  if d ≤ 5*R then 0 else if d ≤ 6*R then (if d%6 = 1 then 2 else 0)
  else if d ≤ 7*R then 0 else if d%18 = 1 then 2 else if d%6 = 1 then 6 else 0

def tick (R : ℕ) (v : Visit) := v.2 * v.1 - delay R v.1 * R

def regular (R d : ℕ) : Prop := d ≤ 4*R ∨ (d ≤ 6*R ∧ d%2 = 1) ∨ (6*R < d ∧ d%6 = 1)
instance (R d) : Decidable (regular R d) := by unfold regular; infer_instance

lemma late_clock {R d j : ℕ} (hd : 4*R < d) (hj : 2 ≤ j) :
    8*R < tick R (d,j) := by
  have w := Nat.mul_le_mul_right d hj
  simp only [tick,delay]; split_ifs <;> omega

lemma fixed_D {R d j : ℕ} (hd : d ≤ 4*R) :
    tick R (d,j) = j*d := by
  simp [tick,delay,show d ≤ 5*R by omega]

lemma fixed_bad {R d : ℕ} (h : ¬regular R d) : delay R d = 0 := by
  unfold regular at h
  unfold delay; split_ifs <;> omega

lemma fit {R d : ℕ} (hd : 2*R < d) (he : d ≤ 8*R) (h : regular R d) :
    ∃ i, permit R i d ∧ (band i).p = delay R d := by
  unfold regular at h
  by_cases h3 : d ≤ 3*R
  · refine ⟨0,?_⟩
    norm_num [permit,band,period,residues,delay,show d ≤ 5*R by omega]
    omega
  by_cases h4 : d ≤ 4*R
  · refine ⟨1,?_⟩
    norm_num [permit,band,period,residues,delay,show d ≤ 5*R by omega]
    omega
  by_cases h5 : d ≤ 5*R
  · refine ⟨2,?_⟩
    norm_num [permit,band,period,residues,delay,h5]
    omega
  by_cases h6 : d ≤ 6*R
  · by_cases z : d%6=1
    · refine ⟨4,?_⟩
      norm_num [permit,band,period,residues,delay,h5,h6,z]
      omega
    · refine ⟨3,?_⟩
      norm_num [permit,band,period,residues,delay,h5,h6,z]
      omega
  by_cases h7 : d ≤ 7*R
  · refine ⟨5,?_⟩
    norm_num [permit,band,period,residues,delay,h5,h6,h7]
    omega
  by_cases z : d%18=1
  · refine ⟨6,?_⟩
    norm_num [permit,band,period,residues,delay,h5,h6,h7,z]
    omega
  · refine ⟨7,?_⟩
    norm_num [permit,band,period,residues,delay,h5,h6,h7,z,show d%6 = 1 by omega]
    omega

def window (V : ScheduleSet) (R s t : ℕ) :=
  V.filter fun v => s ≤ tick R v ∧ tick R v ≤ t

def rogue (R k s t d : ℕ) : ScheduleSet :=
  ((Icc 1 k).filter fun j => 4*R < d ∧ s ≤ j*d ∧ j*d ≤ t).image fun j => (d,j)

lemma rogue_size {s t R : ℕ} (width : t ≤ s+8*R) (k d : ℕ) :
    (rogue R k s t d).card ≤ 2 := by
  let D := (Icc 1 k).filter fun j => 4*R < d ∧ s ≤ j*d ∧ j*d ≤ t
  refine card_image_le.trans (show D.card ≤ 2 from ?_)
  by_cases h : D.Nonempty
  · let l := D.min' h
    have ml : l ∈ D := D.min'_mem h
    have a := (mem_filter.mp ml).2
    have inc : D ⊆ Icc l (l+1) := by
      intro j hj
      have b := (mem_filter.mp hj).2
      refine mem_Icc.mpr ⟨D.min'_le _ hj,?_⟩
      by_contra! p
      have z := Nat.mul_le_mul_right d (show l+2 ≤ j by omega)
      rw [add_mul] at z; omega
    exact (card_le_card inc).trans (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; decide

structure Blueprint (V : ScheduleSet) (R k W : ℕ) (B : NSet) : Prop where
  pos : 0 < R
  low : 6*R < W
  high : W < 8*R
  multiple : W%6=0
  slack : 200*(10*k+2*B.card+2)+200 ≤ 2*R
  spare : 6*(10*k+2*B.card+2)+6 ≤ 8*R-W
  row : ∀ d j : ℕ, (d,j) ∈ V →
    2*R < d ∧ d ≤ 8*R ∧ 2 ≤ j ∧ j ≤ k ∧ W < tick R (d,j) ∧ (regular R d ∨ d ∈ B)

namespace Blueprint
variable {V : ScheduleSet} {R k W : ℕ} {B : NSet} (m : Blueprint V R k W B)
include m

theorem late {s t : ℕ} (hs : 8*R ≤ s) (w : t ≤ s+8*R) :
    200*(window V R s t).card ≤ 199*(t-s)+200*(10*k+2*B.card) := by
  have inc : window V R s t ⊆ ordinary R k s t ∪ B.biUnion (rogue R k s t) := by
    rintro ⟨d,j⟩ hz
    obtain ⟨hv,l,u⟩ := mem_filter.mp hz
    obtain ⟨a,b,hj,jk,_,he⟩ := m.row d j hv
    have index : j ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,jk⟩
    by_cases good : regular R d
    · obtain ⟨i,h,g⟩ := fit a b good
      simp only [tick] at l u
      exact mem_union_left _ (ordinary_mem i index h (by rw [g]; omega) (by rw [g]; omega))
    · have hd : 4*R < d := lt_of_not_ge fun f => good (Or.inl f)
      simp only [tick,fixed_bad good,Nat.zero_mul,Nat.sub_zero] at l u
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,he.resolve_left good,mem_image.mpr
        ⟨j,mem_filter.mpr ⟨index,hd,l,u⟩,rfl⟩⟩)
  have cv : 200*(ordinary R k s t).card ≤ 199*(t-s)+200*(10*k) := by
    have v := volume (k:=k) (t:=t) m.pos hs
    have h' : (200:ℚ)*(ordinary R k s t).card ≤ 199*((t-s:ℕ):ℚ)+200*(10*k) := by linarith
    exact_mod_cast h'
  have rv : (B.biUnion (rogue R k s t)).card ≤ 2*B.card := by
    refine card_biUnion_le.trans ((sum_le_sum (fun d _ => rogue_size w k d)).trans ?_)
    simp [mul_comm]
  have both := (card_le_card inc).trans (card_union_le _ _)
  omega

omit m in
private def earlyLine (l t j : ℕ) : ScheduleSet :=
  (Ioc (l/j) (t/j)).image fun d => (d,j)

theorem early {l t : ℕ} (ht : t ≤ 8*R) :
    (window V R (l+1) t).card ≤ (t/2-l/2) + (t/3-l/3) := by
  have inc : window V R (l+1) t ⊆ earlyLine l t 2 ∪ earlyLine l t 3 := by
    rintro ⟨d,j⟩ h
    obtain ⟨hv,lb,ub⟩ := mem_filter.mp h
    obtain ⟨lo,_,hj,_,_,_⟩ := m.row d j hv
    have d0 : d ≤ 4*R := le_of_not_gt fun b => (late_clock b hj).not_ge (ub.trans ht)
    rw [fixed_D d0] at lb ub
    have ij : (d,j) ∈ earlyLine l t j := by
      have jp : 0 < j := by omega
      exact mem_image.mpr ⟨d,mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul jp).mpr (by rw [mul_comm]; omega),
         (Nat.le_div_iff_mul_le jp).mpr (by rw [mul_comm]; exact ub)⟩,rfl⟩
    have choice : j = 2 ∨ j = 3 := by
      by_contra! z
      have w := Nat.mul_le_mul_right d (show 4 ≤ j by omega)
      omega
    rcases choice with rfl | rfl
    · exact mem_union_left _ ij
    · exact mem_union_right _ ij
  refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_image_le.trans (Nat.card_Ioc _ _).le)
    (card_image_le.trans (Nat.card_Ioc _ _).le)

theorem sharp {t : ℕ} (ht : W ≤ t) (tu : t ≤ 8*R) :
    6*(window V R (W+1) t).card ≤ 5*(t-W) := by
  have v := m.early (l:=W) tu
  have y := m.multiple
  omega

omit m in
lemma split_at {s t a : ℕ} :
    (window V R s t).card ≤ (window V R s a).card + (window V R a t).card := by
  have inc : window V R s t ⊆ window V R s a ∪ window V R a t := by
    intro v h
    obtain ⟨hv,l,r⟩ := mem_filter.mp h
    rcases le_total (tick R v) a with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,l,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hh,r⟩)
  exact (card_le_card inc).trans (card_union_le _ _)

theorem compact {s t d : ℕ} (hs : W < s) (g : t=s+d)
    (lo : 2*R < d) (hi : d ≤ 8*R) : (window V R s t).card ≤ d := by
  have v := m.slack
  by_cases a : 8*R ≤ s
  · have h := m.late (t:=t) a (by omega)
    omega
  have succ : s-1+1=s := by omega
  by_cases b : t ≤ 8*R
  · have h := m.early (l:=s-1) b
    rw [succ] at h
    omega
  have u := m.early (l:=s-1) (t:=8*R) le_rfl
  rw [succ] at u
  have z := m.late (s:=8*R) (t:=t) le_rfl (by omega)
  have e := split_at (V:=V) (R:=R) (s:=s) (t:=t) (a:=8*R)
  omega

theorem head {t : ℕ} (ht : W < t) (cap : t ≤ W+8*R) :
    W+(window V R (W+1) t).card ≤ t ∧
    (8*R < t → W+(window V R (W+1) t).card < t) := by
  have v := m.high
  by_cases b : t ≤ 8*R
  · have g := m.sharp ht.le b
    omega
  have g := m.sharp v.le le_rfl
  have z := m.late (s:=8*R) (t:=t) le_rfl (by omega)
  have e := split_at (V:=V) (R:=R) (s:=W+1) (t:=t) (a:=8*R)
  have y := m.spare
  omega

#print axioms late
#print axioms compact
#print axioms head
end Blueprint
end MultiVisit
