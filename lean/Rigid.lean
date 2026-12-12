import Calendar
namespace MultiVisit
open Finset

variable {D : NSet} {T : Times} {k : ℕ}
theorem Schedule.inj (s : Schedule D k T) : Set.InjOn T ↑(visits D k) := by
  apply card_image_iff.mp
  rw [s.slots]
  simp [visits,Nat.card_Icc,Nat.card_Ioc,Nat.mul_comm]

theorem Schedule.bound (s : Schedule D k T) {v : Visit}
    (h : v ∈ visits D k) : 0 < T v ∧ T v ≤ due v := by
  obtain ⟨d,j⟩ := v
  change 0 < T (d,j) ∧ T (d,j) ≤ j*d
  induction j with
  | zero => have := in_visits.mp h; omega
  | succ j ih =>
    obtain ⟨hd,j1,jk⟩ := in_visits.mp h
    have x := s.gap d hd _ j1 jk
    rw [Nat.succ_mul]
    by_cases b : j=0
    · subst j; simp at x; simpa using x
    rw [if_neg (by omega), Nat.add_sub_cancel] at x
    have y := ih (in_visits.mpr ⟨hd,by omega,by omega⟩)
    omega

def Tight (D : NSet) (k n : ℕ) := n ≤ (front D k n).card

theorem Schedule.after (s : Schedule D k T) {n : ℕ}
    (tight : Tight D k n) {v : Visit} (h : v ∈ visits D k) (e : n < due v) : n < T v := by
  let A := front D k n
  have w : A.image T ⊆ Ioc 0 n := by
    intro i hi
    obtain ⟨u,m,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_Ioc.mpr ⟨(s.bound a).1, (s.bound a).2.trans b⟩
  have inc : A ⊆ visits D k := filter_subset _ _
  have z : A.image T = Ioc 0 n := eq_of_subset_of_card_le w (by
    rw [card_image_iff.mpr (s.inj.mono (show (A : Set Visit) ⊆ ↑(visits D k) from inc)),
        Nat.card_Ioc, Nat.sub_zero]
    exact tight)
  by_contra! t
  have p : T v ∈ A.image T := z.symm ▸ mem_Ioc.mpr ⟨(s.bound h).1,t⟩
  obtain ⟨u,m,r⟩ := mem_image.mp p
  have eq := s.inj (inc m) h r
  exact (not_le_of_gt e) (eq ▸ (mem_filter.mp m).2)

namespace Data
variable {a : Scale} (s : Data a)

theorem tight_cut {n : ℕ} (e : n = 4*a.R ∨
    (2*a.U ≤ n ∧ n ≤ 2*a.F ∧ (n+1)%6 ≠ 0)) : Tight s.jobs a.k n := by
  obtain ⟨p⟩ := Plan.available s
  have cover : Ioc 0 n ⊆ (front s.jobs a.k n).image p.table := by
    intro t h
    obtain ⟨t0,tn⟩ := mem_Ioc.mp h
    have y := a.lowW
    have g := a.highW
    have z := a.highZ
    have tf : t ∈ (front s.jobs a.k (2*a.F)).image p.table := by
      rw [p.calendar]; exact mem_Ioc.mpr (by omega)
    obtain ⟨⟨d,j⟩,m,rfl⟩ := mem_image.mp tf
    obtain ⟨hd,j1,jk,jW⟩ := front_iff.mp m
    refine mem_image.mpr ⟨(d,j),front_iff.mpr ⟨hd,j1,jk,?_⟩,rfl⟩
    have z1 : d ∈ a.small ∨ d ∈ s.X ∨ s.Late d := s.files.mp hd
    rcases z1 with b|x|q
    · have := small_due b jk; omega
    · rcases lt_or_eq_of_le jk with j2|rfl
      · have := s.early_x x j2; omega
      · rw [p.table_X x,p.last_row] at tn
        have b1 := (s.zr _ (mem_out p.last x)).1
        have b2 := s.x_due x le_rfl
        omega
    · rw [p.table_L q] at tn
      have := q.cut j1 jW; omega
  have z := (card_le_card cover).trans card_image_le
  rw [Nat.card_Ioc,Nat.sub_zero] at z
  exact z

theorem X_job {x : ℕ} (h : x ∈ s.X) : x ∈ s.jobs := s.files.mpr (.inr (.inl h))

def Locked (s : Data a) (f : ℕ) := a.U < f ∧ f ≤ a.F ∧ f ∉ s.Y

theorem lock_core {f : ℕ} (h : s.Locked f) : f ∈ s.core := by
  obtain ⟨l,u,o⟩ := h
  have v := a.late
  have w := a.highW
  refine s.cores.mpr ⟨by omega,by omega,?_⟩
  intro b
  rcases mem_union.mp b with b|b
  · have := (a.short_holes b).2; omega
  · exact o b

theorem lock_job {f : ℕ} (h : s.Locked f) : f ∈ s.jobs :=
  s.files.mpr (.inr (.inr (.inl (s.lock_core h))))

lemma first_two (w : Schedule s.jobs a.k T) {f : ℕ} (h : s.Locked f) :
    T (f,1) ≤ f ∧ T (f,2) ≤ T (f,1)+f := by
  have k := a.k4
  have u := (w.gap f (s.lock_job h) 1 le_rfl (by omega)).2
  have v := (w.gap f (s.lock_job h) 2 (by decide) (by omega)).2
  exact ⟨by simpa using u, v⟩

lemma ordinary (w : Schedule s.jobs a.k T) {f : ℕ} (h : s.Locked f) (u : f%3 ≠ 0) :
    T (f,1) = f := by
  have k := a.k4
  have z := s.first_two w h
  have ⟨v,r,_⟩ := h
  have b := s.tight_cut (n:=2*f-1) (Or.inr (by omega))
  have q := w.after b (v:=(f,2)) (in_visits.mpr ⟨s.lock_job h,by omega,by omega⟩)
    (by simp only [due]; omega)
  omega

theorem rigid (w : Schedule s.jobs a.k T) {f : ℕ} (h : s.Locked f) : T (f,1) = f := by
  by_cases r : f%3 ≠ 0
  · exact s.ordinary w h r
  have k := a.k4
  have z := s.first_two w h
  have e := a.evenU
  have ⟨v,l,_⟩ := h
  have b := s.tight_cut (n:=2*f-2) (Or.inr (by omega))
  have q := w.after b (v:=(f,2)) (in_visits.mpr ⟨s.lock_job h,by omega,by omega⟩)
    (by simp only [due]; omega)
  have y : s.Locked (f-1) := by
    refine ⟨by omega,by omega,fun p => ?_⟩
    have := s.yr _ p; omega
  have g := s.ordinary w y (by omega)
  by_contra neq
  have m := w.inj ((in_visits (d:=f) (j:=1)).mpr ⟨s.lock_job h,le_rfl,by omega⟩)
    ((in_visits (d:=f-1) (j:=1)).mpr ⟨s.lock_job y,le_rfl,by omega⟩) (by omega)
  have := congrArg Prod.fst m
  change f = f-1 at this
  omega

def Q (T : Times) := s.X.image (fun x => T (x,a.k-1))
def Last (T : Times) := s.X.image (fun x => T (x,a.k))

theorem xinj (w : Schedule s.jobs a.k T) {i : ℕ} (g : 1 ≤ i ∧ i ≤ a.k) :
    Set.InjOn (fun x => T (x,i)) ↑s.X := by
  intro x hx y hy eq
  exact congrArg Prod.fst (w.inj (in_visits.mpr ⟨s.X_job hx,g⟩)
    (in_visits.mpr ⟨s.X_job hy,g⟩) eq)

theorem Q_total (w : Schedule s.jobs a.k T) :
    total (s.Q T) ≤ total s.Y ∧ (total (s.Q T) = total s.Y → s.Q T = s.Y) := by
  have k := a.k4
  apply lower_total (n:=a.U)
  · rw [Q,card_image_iff.mpr (s.xinj w (by omega)),s.cardX,s.cardY]
  · intro t ht hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have v : (x,a.k-1) ∈ visits s.jobs a.k := in_visits.mpr ⟨s.X_job hx,by omega,by omega⟩
    have b := (w.bound v).2.trans (s.early_x hx (show a.k-1 < a.k by omega))
    by_contra! e
    have f : s.Locked (T (x,a.k-1)) := ⟨e,b,hy⟩
    have z := w.inj ((in_visits (j:=1)).mpr ⟨s.lock_job f,le_rfl,by omega⟩) v (s.rigid w f)
    have p : 1 = a.k-1 := congrArg Prod.snd z
    omega
  · exact fun t h _ => (s.yr t h).1

theorem last_after (w : Schedule s.jobs a.k T) {x : ℕ} (h : x ∈ s.X) :
    4*a.R < T (x,a.k) := by
  have k := a.k4
  exact w.after (s.tight_cut (Or.inl rfl))
    (in_visits.mpr ⟨s.X_job h,by omega,le_rfl⟩) (s.last_x h)

#print axioms tight_cut
#print axioms rigid
#print axioms Q_total
end Data
end MultiVisit
