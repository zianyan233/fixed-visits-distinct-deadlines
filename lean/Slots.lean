import Flow
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Prod

namespace MultiVisit
open Finset
abbrev Times := Visit → ℕ

def key (R : ℕ) (v : Visit) := toLex (tick R v, toLex v)

def prior (V : ScheduleSet) (R : ℕ) (v : Visit) :=
  V.filter fun u => key R u ≤ key R v

def stamp (V : ScheduleSet) (R W : ℕ) (v : Visit) :=
  W+(prior V R v).card

lemma key_tick {R : ℕ} {u v : Visit} (h : key R u ≤ key R v) :
    tick R u ≤ tick R v := by
  rcases Prod.Lex.le_iff.mp h with g|⟨e,_⟩
  · exact le_of_lt g
  · exact e.le

lemma before_key {R : ℕ} {u v : Visit} (h : tick R u < tick R v) :
    key R u < key R v := Prod.Lex.lt_iff.mpr (Or.inl h)

variable {R W k : ℕ} {V : ScheduleSet} {B : NSet} {u v : Visit}

lemma stamp_pos (x : v ∈ V) (R W : ℕ) :
    W < stamp V R W v ∧ stamp V R W v ≤ W+V.card := by
  have p : 0 < (prior V R v).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨x,le_rfl⟩⟩
  exact ⟨Nat.lt_add_of_pos_right p, Nat.add_le_add_left (card_le_card (filter_subset _ _)) _⟩

lemma stamp_lt (x : v ∈ V) (W : ℕ) (h : key R u < key R v) :
    stamp V R W u < stamp V R W v := by
  have inc : prior V R u ⊆ prior V R v := by
    intro z hz
    obtain ⟨y,r⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨y,r.trans h.le⟩
  have proper : prior V R u ⊂ prior V R v := (ssubset_iff_of_subset inc).mpr
    ⟨v,mem_filter.mpr ⟨x,le_rfl⟩,fun hv => h.not_ge (mem_filter.mp hv).2⟩
  exact Nat.add_lt_add_left (card_lt_card proper) _

theorem stamp_inj (R W : ℕ) (V : ScheduleSet) : Set.InjOn (stamp V R W) ↑V := by
  intro a ha b hb e
  rcases lt_trichotomy (key R a) (key R b) with w|w|w
  · exact False.elim ((stamp_lt hb W w).ne e)
  · exact congrArg (fun z => ofLex (ofLex z).2) w
  · exact False.elim ((stamp_lt ha W w).ne e.symm)

namespace Blueprint
variable (m : Blueprint V R k W B)
include m

lemma first {d j : ℕ} (hv : (d,j) ∈ V) (base : (j-1)*d ≤ W) :
    stamp V R W (d,j) ≤ j*d ∧ (4 ≤ j → stamp V R W (d,j) < j*d) := by
  obtain ⟨lo,hi,hj,_,start,_⟩ := m.row d j hv
  let v := (d,j)
  have low (z : Visit) (hz : z ∈ V) : W < tick R z := by
    obtain ⟨d',j'⟩ := z; exact (m.row d' j' hz).2.2.2.2.1
  have inc : prior V R v ⊆ window V R (W+1) (tick R v) := by
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨a,low u a,key_tick b⟩
  have abs : j*d ≤ W+8*R := by
    rw [Nat.sub_mul,Nat.one_mul] at base
    omega
  have cl : tick R v ≤ j*d := Nat.sub_le _ _
  obtain ⟨a,b⟩ := m.head start (cl.trans abs)
  have z := Nat.add_le_add_left (card_le_card inc) W
  refine ⟨z.trans (a.trans cl),?_⟩
  intro j4
  by_cases d4 : d ≤ 4*R
  · have y := Nat.mul_le_mul_right d j4
    have t : 8*R < tick R v := by rw [show v=(d,j) from rfl,fixed_D d4]; omega
    exact lt_of_le_of_lt z ((b t).trans_le cl)
  · exact lt_of_le_of_lt z ((b (late_clock (by omega) hj)).trans_le cl)

lemma successive {d j : ℕ} (a : (d,j) ∈ V) (b : (d,j+1) ∈ V) :
    stamp V R W (d,j) < stamp V R W (d,j+1) ∧
    stamp V R W (d,j+1) ≤ stamp V R W (d,j)+d := by
  obtain ⟨lo,hi,_,_,start,_⟩ := m.row d j a
  have gap : tick R (d,j+1) = tick R (d,j)+d := by
    simp only [tick,Nat.add_mul,Nat.one_mul] at start ⊢
    omega
  have sharp := m.compact start gap lo hi
  have inc : prior V R (d,j+1) ⊆
      prior V R (d,j) ∪ window V R (tick R (d,j)) (tick R (d,j+1)) := by
    intro u hu
    obtain ⟨uV,x⟩ := mem_filter.mp hu
    by_cases h : key R u ≤ key R (d,j)
    · exact mem_union_left _ (mem_filter.mpr ⟨uV,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨uV,key_tick (le_of_not_ge h),key_tick x⟩)
  have size := (card_le_card inc).trans (card_union_le _ _)
  refine ⟨stamp_lt b W (before_key (by omega)),?_⟩
  unfold stamp
  omega

end Blueprint

def visits (D : NSet) (k : ℕ) := D ×ˢ Icc 1 k
def due (v : Visit) := v.2*v.1
def front (D : NSet) (k W : ℕ) := (visits D k).filter (fun v => due v ≤ W)
def rest (D : NSet) (k W : ℕ) := (visits D k).filter (fun v => W < due v)

@[simp] theorem in_visits {D : NSet} {d j : ℕ} : (d,j) ∈ visits D k ↔
    d ∈ D ∧ 1 ≤ j ∧ j ≤ k := by simp [visits]

lemma counts (D : NSet) (k W : ℕ) : (front D k W).card + (rest D k W).card = k*D.card := by
  have h := card_filter_add_card_filter_not (s:=visits D k) (fun v => due v ≤ W)
  simpa [front,rest,not_le,visits,Nat.card_Icc, Nat.mul_comm] using h

structure Schedule (D : NSet) (k : ℕ) (f : Times) : Prop where
  gap : ∀ d ∈ D, ∀ j, 1 ≤ j → j ≤ k →
    (if j=1 then 0 else f (d,j-1)) < f (d,j) ∧
    f (d,j) ≤ (if j=1 then 0 else f (d,j-1)) + d
  slots : (visits D k).image f = Ioc 0 (k*D.card)

def Feasible (D : NSet) (k : ℕ) := ∃ f, Schedule D k f

lemma stamp_slots (V : ScheduleSet) (R W : ℕ) :
    V.image (stamp V R W) = Ioc W (W+V.card) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨x,h,rfl⟩ := mem_image.mp hv
    exact mem_Ioc.mpr (stamp_pos h R W)
  · rw [card_image_iff.mpr (stamp_inj R W V),Nat.card_Ioc]; omega

structure Ready (D : NSet) (k W : ℕ) (f : Times) : Prop where
  bij : Set.InjOn f ↑(front D k W)
  onto : (front D k W).image f = Ioc 0 W
  safe : ∀ d ∈ D, ∀ j, 1 ≤ j → j ≤ k → j*d ≤ W →
    (if j=1 then 0 else f (d,j-1)) < f (d,j) ∧
    f (d,j) ≤ (if j=1 then 0 else f (d,j-1)) + d
  edge : ∀ d ∈ D, ∀ j, 1 ≤ j → j < k → j*d ≤ W → W < (j+1)*d →
    j*d ≤ f (d,j) ∨ (3 ≤ j ∧ j*d ≤ f (d,j)+1)

theorem finish {D : NSet} {f : Times} (r : Ready D k W f)
    (b : Blueprint (rest D k W) R k W B) : Feasible D k := by
  let A := rest D k W
  let g := stamp A R W
  let h : Times := fun v => if due v ≤ W then f v else g v
  have in_front {d j : ℕ} (hd : j*d ≤ W) : h (d,j) = f (d,j) := if_pos hd
  have in_tail {d j : ℕ} (hd : W < j*d) : h (d,j) = g (d,j) := if_neg hd.not_ge
  have size : (front D k W).card = W := by
    rw [←card_image_iff.mpr r.bij,r.onto,Nat.card_Ioc,Nat.sub_zero]
  refine ⟨h,?_,?_⟩
  · intro d hd j j0 jk
    by_cases cut : j*d ≤ W
    · rw [in_front cut,in_front ((Nat.mul_le_mul_right d (Nat.sub_le j 1)).trans cut)]
      exact r.safe d hd j j0 jk cut
    have tail : (d,j) ∈ A := mem_filter.mpr ⟨in_visits.mpr ⟨hd,j0,jk⟩,lt_of_not_ge cut⟩
    have j2 := (b.row _ _ tail).2.2.1
    rw [if_neg (by omega : j ≠ 1),in_tail (lt_of_not_ge cut)]
    by_cases first : (j-1)*d ≤ W
    · rw [in_front first]
      have hf : (d,j-1) ∈ front D k W :=
        mem_filter.mpr ⟨in_visits.mpr ⟨hd,by omega,by omega⟩,first⟩
      have cap := (mem_Ioc.mp (show f (d,j-1) ∈ Ioc 0 W by
        rw [←r.onto]; exact mem_image_of_mem _ hf)).2
      have pos : W < g (d,j) := (stamp_pos tail R W).1
      obtain ⟨p,q⟩ := b.first tail first
      change g (d,j) ≤ _ at p
      change 4 ≤ j → g (d,j) < _ at q
      have e := r.edge d hd (j-1) (by omega) (by omega) first
        (by rw [Nat.sub_add_cancel j0]; omega)
      rw [Nat.sub_mul,Nat.one_mul] at e
      omega
    · rw [in_tail (lt_of_not_ge first)]
      have prev : (d,j-1) ∈ A :=
        mem_filter.mpr ⟨in_visits.mpr ⟨hd,by omega,by omega⟩,lt_of_not_ge first⟩
      have cur : (d,j-1+1) ∈ A := by rw [Nat.sub_add_cancel j0]; exact tail
      have z := b.successive prev cur
      rw [Nat.sub_add_cancel j0] at z; exact z
  · have t : front D k W ∪ A = visits D k := by
      ext v; simp only [front,A,rest,mem_union,mem_filter]
      by_cases a : due v ≤ W <;> simp [a,show (W < due v) ↔ ¬due v ≤ W by omega]
    have front_eq : (front D k W).image h = (front D k W).image f :=
      image_congr fun _ hv => if_pos (mem_filter.mp hv).2
    have back_eq : A.image h = A.image g :=
      image_congr fun _ hv => if_neg (mem_filter.mp hv).2.not_ge
    rw [←t,image_union,front_eq,r.onto,back_eq,stamp_slots]
    have y : W + A.card = k*D.card := size ▸ counts D k W
    rw [←y]
    ext v; simp only [mem_union,mem_Ioc]; omega

#print axioms stamp_inj
#print axioms Blueprint.first
#print axioms Blueprint.successive
#print axioms finish
end MultiVisit
