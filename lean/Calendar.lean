import Stub
namespace MultiVisit
open Finset

lemma front_iff {D : NSet} {k W d j : ℕ} : (d,j) ∈ front D k W ↔
    d ∈ D ∧ 1 ≤ j ∧ j ≤ k ∧ j*d ≤ W := by
  rw [front,mem_filter,in_visits]
  simp only [due,and_assoc]

variable {a : Scale} {D : Data a}
variable {d f i j : ℕ}

lemma small_free (D : Data a) (p : d ∈ a.small) (j1 : 1 ≤ j) (jk : j ≤ a.k) :
    a.cycle d j ∉ D.selected := by
  obtain ⟨q,u⟩ := a.cycle_place p j1 jk
  have v := (mem_Ioc.mp q).2
  intro b
  rcases mem_union.mp b with b|z
  · rcases mem_union.mp b with b|y
    · exact u b
    · have := D.yr _ y; have := a.late; omega
  · have := D.zr _ z; omega

namespace Plan
variable (P : Plan D)
def table (v : Visit) : ℕ :=
  if v.1 ∈ a.small then a.cycle v.1 v.2 else
    if v.1 ∈ D.X then P.chosen v.1 v.2 else stub v.1 v.2

lemma table_P (h : d ∈ a.small) (j : ℕ) : P.table (d,j) = a.cycle d j := if_pos h
lemma table_X (h : d ∈ D.X) (j : ℕ) : P.table (d,j) = P.chosen d j := by
  have b : d ∉ a.small := fun e => by
    have := (a.small_at.mp e).2; have := a.endP; have := D.xr d h; omega
  exact (if_neg b).trans (if_pos h)
lemma table_L (h : D.Late d) (j : ℕ) : P.table (d,j) = stub d j := by
  have x := h.hi; have y := a.after; have z := a.endP
  have p : d ∉ a.small := fun e => by have := (a.small_at.mp e).2; omega
  have q : d ∉ D.X := fun e => by have := D.xr _ e; omega
  exact (if_neg p).trans (if_neg q)

lemma conflicts_left (p : d ∈ a.small) (h : D.Late f)
    (i1 : 1 ≤ i) (ik : i ≤ a.k) (j1 : 1 ≤ j) (jW : j*f ≤ 2*a.F) :
    P.table (d,i) ≠ P.table (f,j) := by
  rw [P.table_P p,P.table_L h]
  have u := (mem_Ioc.mp (a.cycle_place p i1 ik).1).2
  have v := (mem_Ioc.mp (h.place j1 jW).1).1
  omega

lemma conflicts_right (x : d ∈ D.X) (h : f ∈ a.small ∨ D.Late f)
    (i1 : 1 ≤ i) (ik : i ≤ a.k) (j1 : 1 ≤ j) (jk : j ≤ a.k) (jW : j*f ≤ 2*a.F) :
    P.table (d,i) ≠ P.table (f,j) := by
  intro e
  have y := (P.covering x i1 ik).2
  rw [P.table_X x] at e
  rw [e] at y
  rcases h with p|p
  · rw [P.table_P p] at y; exact small_free D p j1 jk y
  · rw [P.table_L p] at y; exact (p.place j1 jW).2 y

theorem injective : Set.InjOn P.table ↑(front D.jobs a.k (2*a.F)) := by
  rintro ⟨d,i⟩ h ⟨f,j⟩ g e
  obtain ⟨hd,i1,ik,iW⟩ := front_iff.mp h
  obtain ⟨hf,j1,jk,jW⟩ := front_iff.mp g
  have a1 : d ∈ a.small ∨ d ∈ D.X ∨ D.Late d := D.files.mp hd
  have a2 : f ∈ a.small ∨ f ∈ D.X ∨ D.Late f := D.files.mp hf
  rw [Prod.mk.injEq]
  rcases a1 with p|x|u <;> rcases a2 with q|y|v
  · rw [P.table_P p,P.table_P q] at e
    exact a.cycle_inj p q i1 ik j1 jk e
  · exact False.elim (P.conflicts_right y (.inl p) j1 jk i1 ik iW e.symm)
  · exact False.elim (P.conflicts_left p v i1 ik j1 jW e)
  · exact False.elim (P.conflicts_right x (.inl q) i1 ik j1 jk jW e)
  · rw [P.table_X x,P.table_X y] at e
    exact P.chosen_inj x y i1 ik j1 jk e
  · exact False.elim (P.conflicts_right x (.inr v) i1 ik j1 jk jW e)
  · exact False.elim (P.conflicts_left q u j1 jk i1 iW e.symm)
  · exact False.elim (P.conflicts_right y (.inr u) j1 jk i1 ik iW e.symm)
  · rw [P.table_L u,P.table_L v] at e
    exact u.unique v i1 j1 iW jW e

theorem calendar : (front D.jobs a.k (2*a.F)).image P.table = Ioc 0 (2*a.F) := by
  have r := a.lowW
  have b := a.below
  ext t
  constructor
  · intro h
    obtain ⟨⟨d,j⟩,g,rfl⟩ := mem_image.mp h
    obtain ⟨hd,j1,jk,jW⟩ := front_iff.mp g
    have l : d ∈ a.small ∨ d ∈ D.X ∨ D.Late d := D.files.mp hd
    rcases l with p|x|u
    · rw [P.table_P p]
      have := mem_Ioc.mp (a.cycle_place p j1 jk).1
      exact mem_Ioc.mpr (by omega)
    · rw [P.table_X x]
      exact (P.covering x j1 jk).1
    · rw [P.table_L u]
      have := mem_Ioc.mp (u.place j1 jW).1
      exact mem_Ioc.mpr (by omega)
  · intro h
    obtain ⟨l,u⟩ := mem_Ioc.mp h
    by_cases z : t ∈ D.selected
    · obtain ⟨d,hd,j,j1,jk,e⟩ := P.chosen_onto z
      have := D.x_due hd jk
      exact mem_image.mpr ⟨(d,j),front_iff.mpr
        ⟨D.files.mpr (.inr (.inl hd)),j1,jk,by omega⟩,(P.table_X hd _).trans e⟩
    by_cases s : t ≤ 2*a.R
    · have o : t ∉ a.holes := fun h => z (mem_union_left _ (mem_union_left _ h))
      obtain ⟨d,hd,j,j1,jk,e⟩ := a.cycle_onto l s o
      have := Data.small_due hd jk
      exact mem_image.mpr ⟨(d,j),front_iff.mpr
        ⟨D.files.mpr (.inl hd),j1,jk,by omega⟩,(P.table_P hd _).trans e⟩
    obtain ⟨d,hd,j,j1,jk,jW,e⟩ := D.full_late (by omega) u z
    exact mem_image.mpr ⟨(d,j),front_iff.mpr
      ⟨D.files.mpr (.inr (.inr hd)),j1,jk,jW⟩,(P.table_L hd _).trans e⟩

theorem ready (h : P.Exact) : Ready D.jobs a.k (2*a.F) P.table := by
  refine ⟨P.injective,P.calendar,?_,?_⟩
  · intro d hd j j1 jk jW
    have l : d ∈ a.small ∨ d ∈ D.X ∨ D.Late d := D.files.mp hd
    rcases l with p|x|u
    · simp only [P.table_P p]; exact a.cycle_safe p j1 jk
    · simp only [P.table_X x]; exact P.chosen_safe h x j1 jk
    · simp only [P.table_L u]; exact u.safe j1 jW
  · intro d hd j j1 jk jW next
    have l : d ∈ a.small ∨ d ∈ D.X ∨ D.Late d := D.files.mp hd
    rcases l with p|x|u
    · have w := a.lowW; have := Data.small_due p (j:=j+1) jk; omega
    · have b := a.below; have := D.x_due x (j:=j+1) jk; omega
    · rw [P.table_L u]; exact u.edge j1 jW
end Plan

theorem forward {D : Data a} (h : Matches D.X D.Y D.Z) : Feasible D.jobs a.k := by
  obtain ⟨p,hp⟩ := Plan.exact_plan h
  exact finish (p.ready hp) D.blueprint

#print axioms Plan.calendar
#print axioms Plan.ready
#print axioms forward
end MultiVisit
