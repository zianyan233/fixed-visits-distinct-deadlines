import Plan

namespace MultiVisit
open Finset
variable {a : Scale}

def stub (d j : ℕ) : ℕ := if j=1 then d else if j=2 then 2*d else third d

namespace Data
variable {D : Data a} {d f i j : ℕ}

def Late (D : Data a) (d : ℕ) := d ∈ D.core ∨ d ∈ D.extra
lemma Late.hi (h : D.Late d) : 2*a.R < d := by
  rcases h with h|h
  · exact (D.cores.mp h).1
  · have := (D.extras.mp h).1; omega

lemma Late.cases (h : D.Late d) (hj : 1 ≤ j) (b : j*d ≤ 2*a.F) :
    j=1 ∨ d ∈ D.core ∧ (j=2 ∨ j=3) := by
  have x := h.hi
  have y := a.highW
  by_cases k : 4 ≤ j
  · have := Nat.mul_le_mul_right d k; omega
  have o : j=1 ∨ 2 ≤ j := by omega
  rcases o with o|o
  · exact Or.inl o
  have v := Nat.mul_le_mul_right d o
  rcases h with h|h
  · exact Or.inr ⟨h,by omega⟩
  · have := (D.extras.mp h).1; omega

lemma Late.safe (h : D.Late d) (hj : 1 ≤ j) (b : j*d ≤ 2*a.F) :
    (if j=1 then 0 else stub d (j-1)) < stub d j ∧
    stub d j ≤ (if j=1 then 0 else stub d (j-1))+d := by
  have x := h.hi
  have y := a.Rpos
  have t := third_info (d:=d) (by omega)
  rcases h.cases hj b with rfl|⟨_,rfl|rfl⟩ <;> norm_num [stub] <;> omega

lemma Late.edge (h : D.Late d) (hj : 1 ≤ j) (b : j*d ≤ 2*a.F) :
    j*d ≤ stub d j ∨ (3 ≤ j ∧ j*d ≤ stub d j+1) := by
  have x := h.hi
  have t := third_info (d:=d) (by omega)
  rcases h.cases hj b with rfl|⟨_,rfl|rfl⟩ <;> norm_num [stub]
  omega

lemma Late.cut (h : D.Late d) (hj : 1 ≤ j) (b : j*d ≤ 2*a.F) :
    j*d = stub d j ∨ (6*a.R < stub d j ∧ j*d = stub d j+1 ∧ j*d % 6=0) := by
  have x := h.hi
  have t := third_info (d:=d) (by omega)
  rcases h.cases hj b with rfl|⟨_,rfl|rfl⟩ <;> norm_num [stub]
  omega

lemma Late.out (h : D.Late d) : d ∉ D.selected := by
  intro b
  rcases mem_union.mp b with b|z
  · have u := (D.block_small b).2
    have w := a.highW
    rcases h with h|h
    · exact (D.cores.mp h).2.2 b
    · have := (D.extras.mp h).1; omega
  · have w := (D.zr d z).1
    rcases h with h|h
    · have := (D.cores.mp h).2.1; omega
    · exact (D.extras.mp h).2.2.1 z

lemma Late.place (h : D.Late d) (hj : 1 ≤ j) (b : j*d ≤ 2*a.F) :
    stub d j ∈ Ioc (2*a.R) (2*a.F) ∧ stub d j ∉ D.selected := by
  have x := h.hi
  have t := third_info (d:=d) (by omega)
  have z := a.after
  have w := a.highW
  rcases h.cases hj b with rfl|⟨_,rfl|rfl⟩
  · exact ⟨mem_Ioc.mpr ⟨x,by simpa [stub] using b⟩,h.out⟩
  · change 2*d ∈ Ioc (2*a.R) (2*a.F) ∧ 2*d ∉ D.selected
    refine ⟨mem_Ioc.mpr (by omega),?_⟩
    intro r
    rcases mem_union.mp r with r|r
    · have := (D.block_small r).2; omega
    · have := D.zr _ r; omega
  · change third d ∈ Ioc (2*a.R) (2*a.F) ∧ third d ∉ D.selected
    refine ⟨mem_Ioc.mpr (by omega),?_⟩
    intro r
    rcases mem_union.mp r with r|r
    · have := (D.block_small r).2; omega
    · have := D.zr _ r; omega

lemma Late.free (h : D.Late d) (q : f ∈ D.core) : d ≠ 2*f ∧ d ≠ third f := by
  have u := (D.cores.mp q).1
  have t := third_info (d:=f) (by omega)
  rcases h with h|h
  · have := (D.cores.mp h).2.1; omega
  · have o := (D.extras.mp h).2.2.2
    exact ⟨fun e => o (shield_mem.mpr ⟨f,q,Or.inl e⟩),fun e => o (shield_mem.mpr ⟨f,q,Or.inr e⟩)⟩

theorem Late.unique (h : D.Late d) (g : D.Late f) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bi : i*d ≤ 2*a.F) (bj : j*f ≤ 2*a.F) (eq : stub d i = stub f j) : d=f ∧ i=j := by
  have u := h.hi
  have v := g.hi
  have s := third_info (d:=d) (by omega)
  have t := third_info (d:=f) (by omega)
  rcases h.cases hi bi with rfl|⟨p,rfl|rfl⟩ <;>
    rcases g.cases hj bj with rfl|⟨q,rfl|rfl⟩ <;> norm_num [stub] at eq ⊢
  all_goals first | omega | have := h.free q; omega | have := g.free p; omega

theorem full_late (D : Data a) {t : ℕ} (x : 2*a.R < t) (y : t ≤ 2*a.F) (o : t ∉ D.selected) :
    ∃ d, D.Late d ∧ ∃ j, 1 ≤ j ∧ j ≤ a.k ∧ j*d ≤ 2*a.F ∧ stub d j=t := by
  have k := a.k4
  by_cases u : t ≤ 4*a.R
  · exact ⟨t, Or.inl (D.cores.mpr ⟨x,u,fun b => o (mem_union_left _ b)⟩),1,le_rfl,
      by omega,by omega,rfl⟩
  by_cases e : t ∈ shield D.core
  · obtain ⟨d,h,rfl|rfl⟩ := shield_mem.mp e
    · exact ⟨d,Or.inl h,2,by omega,by omega,y,rfl⟩
    · have s := (D.cores.mp h).1
      have v := third_info (d:=d) (by omega)
      have g := a.evenW
      exact ⟨d,Or.inl h,3,by omega,by omega,by omega,rfl⟩
  · exact ⟨t, Or.inr (D.extras.mpr ⟨by omega,y,fun z => o (mem_union_right _ z),e⟩),1,
      le_rfl,by omega,by omega,rfl⟩

#print axioms Late.unique
#print axioms full_late
end Data
end MultiVisit
