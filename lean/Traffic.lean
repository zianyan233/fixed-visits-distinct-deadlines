import Bands
namespace MultiVisit
open Finset

def permit (R : ℕ) (i : Fin 8) (d : ℕ) : Prop :=
  (band i).a * R < d ∧ d ≤ (band i).b * R ∧ d % period i ∈ residues i

instance (R i d) : Decidable (permit R i d) := by unfold permit; infer_instance

def row (R s t : ℕ) (i : Fin 8) (j : ℕ) : NSet :=
  (Ioc ((band i).a*R) ((band i).b*R)).filter fun d =>
    d % period i ∈ residues i ∧ s+(band i).p*R ≤ j*d ∧ j*d ≤ t+(band i).p*R

theorem row_mem {R s t d j : ℕ} {i : Fin 8} :
    d ∈ row R s t i j ↔ permit R i d ∧ s+(band i).p*R ≤ j*d ∧ j*d ≤ t+(band i).p*R := by
  simp only [row,mem_filter,mem_Ioc,permit]; tauto

def inCell (q j : ℕ) (i : Fin 8) := j ∈ Ioc ((band i).lower q) ((band i).upper q)
instance (q j i) : Decidable (inCell q j i) := by unfold inCell; infer_instance

def unit (i : Fin 8) (j : ℕ) : ℚ := (band i).w / 18 * (1/(j:ℚ))
def cost (i : Fin 8) (q j : ℕ) : ℚ := if inCell q j i then unit i j else 0

lemma cell_cost {q : ℕ} (h : 8 ≤ q) (i : Fin 8) (k : ℕ) :
    ∑ j ∈ Icc 1 k, cost i q j ≤ (band i).major q := by
  let e := Ioc ((band i).lower q) ((band i).upper q)
  have inc : ((Icc 1 k).filter fun j => inCell q j i) ⊆ e :=
    fun _ h' => (mem_filter.mp h').2
  unfold cost
  rw [←sum_filter]
  calc
    _ ≤ ∑ j ∈ e, unit i j :=
      sum_le_sum_of_subset_of_nonneg inc fun j _ _ => by unfold unit; positivity
    _ ≤ _ := by
      unfold unit Track.major
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (chord (pos_upper h i)) (by positivity)

lemma gridstep {R s t j lo hi : ℕ} (hR : 0 < R) {i : Fin 8} (a : lo ∈ row R s t i j)
    (b : hi ∈ row R s t i j) :
    Ico (j*lo-(band i).p*R) (j*hi-(band i).p*R) ⊆
    (Ico s t).filter (fun v => inCell (v/R) j i) := by
  obtain ⟨⟨flag,_,_⟩,low,_⟩ := row_mem.mp a
  obtain ⟨⟨_,roof,_⟩,_,high⟩ := row_mem.mp b
  obtain ⟨ha,hab,_⟩ := well i
  have hb := ha.trans_le hab
  intro v hv
  obtain ⟨vl,vu⟩ := mem_Ico.mp hv
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ioc.mpr ⟨?_,?_⟩⟩
  · change (v/R+(band i).p)/(band i).b < j
    rw [Nat.div_lt_iff_lt_mul hb]
    have hh := Nat.mul_le_mul_left j roof
    rw [←mul_assoc] at hh
    have g := (Nat.div_mul_le_self v R)
    have z : (v/R+(band i).p)*R < j*(band i).b*R := by rw [add_mul]; omega
    exact (Nat.mul_lt_mul_right hR).mp z
  · change j ≤ (v/R+(band i).p)/(band i).a
    rw [Nat.le_div_iff_mul_le ha]
    have hh := Nat.mul_le_mul_left j flag.le
    rw [←mul_assoc] at hh
    have g : v < (v/R+1)*R := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hR
    have z : j*(band i).a*R < (v/R+(band i).p+1)*R := by
      rw [add_right_comm (v/R),add_mul]; omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hR).mp z)

lemma row_cost {R s t j : ℕ} (hR : 0 < R) (hj : 0 < j) (i : Fin 8) :
    ((row R s t i j).card:ℚ) ≤ (band i).c + ∑ v ∈ Ico s t, cost i (v/R) j := by
  let A := row R s t i j
  let B := (Ico s t).filter (fun v => inCell (v/R) j i)
  have eq : (∑ v ∈ Ico s t, cost i (v/R) j) = (B.card:ℚ) * unit i j := by
    unfold cost
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  rw [eq]
  by_cases h : A.Nonempty
  · let l := A.min' h
    let u := A.max' h
    have e : l ∈ row R s t i j := A.min'_mem h
    have f : u ∈ row R s t i j := A.max'_mem h
    have cnt : j*(u-l) ≤ B.card := by
      have g := card_le_card (gridstep hR e f)
      have h1 := (row_mem.mp e).2.1
      have h2 := (row_mem.mp f).2.1
      rw [Nat.card_Ico] at g
      rw [Nat.mul_sub]
      unfold B; omega
    have bound : ((u-l:ℕ):ℚ) * j ≤ B.card := by
      exact_mod_cast (Nat.mul_comm (u-l) j).le.trans cnt
    have x : ((u-l:ℕ):ℚ) ≤ (B.card:ℚ)/j := (le_div_iff₀ (by positivity)).mpr bound
    refine (lattice i A (l:=l) (u:=u) (fun d hd =>
      ⟨A.min'_le _ hd,A.le_max' _ hd,(row_mem.mp hd).1.2.2⟩)).trans ?_
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left x (by positivity : (0:ℚ) ≤ (band i).w/18)).trans_eq ?_
    unfold unit
    ring
  · have e : row R s t i j = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [e,card_empty,Nat.cast_zero]
    unfold unit; positivity

def wave (R s t : ℕ) (i : Fin 8) (j : ℕ) : ScheduleSet :=
  (row R s t i j).image fun d => (d,j)

def ordinary (R k s t : ℕ) : ScheduleSet :=
  univ.biUnion fun i => (Icc 1 k).biUnion fun j => wave R s t i j

lemma ordinary_mem {R s t k d j : ℕ} (i : Fin 8) (hj : j ∈ Icc 1 k)
    (hd : permit R i d) (lo : s+(band i).p*R ≤ j*d) (hi : j*d ≤ t+(band i).p*R) :
    (d,j) ∈ ordinary R k s t :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,hj,mem_image.mpr
    ⟨d,row_mem.mpr ⟨hd,lo,hi⟩,rfl⟩⟩⟩

lemma unit_total : ∑ i, ((band i).c:ℚ) = 10 := by
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  decide +kernel

theorem volume {R s t k : ℕ} (hR : 0 < R) (hs : 8*R ≤ s) :
    ((ordinary R k s t).card:ℚ) ≤ (k:ℚ)*10 + ((t-s:ℕ):ℚ)*(199/200) := by
  have x : (ordinary R k s t).card ≤ ∑ i, ∑ j ∈ Icc 1 k, (row R s t i j).card := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)
  have cell (v : ℕ) (hv : v ∈ Ico s t) :
      ∑ i, ∑ j ∈ Icc 1 k, cost i (v/R) j ≤ 199/200 := by
    have hq := (Nat.le_div_iff_mul_le hR).mpr (hs.trans (mem_Ico.mp hv).1)
    exact (sum_le_sum fun i _ => cell_cost hq i k).trans (all_cells hq)
  calc
    _ ≤ ∑ i, ∑ j ∈ Icc 1 k, ((row R s t i j).card:ℚ) := by exact_mod_cast x
    _ ≤ ∑ i, ∑ j ∈ Icc 1 k, (((band i).c:ℚ) + ∑ v ∈ Ico s t, cost i (v/R) j) :=
      sum_le_sum fun i _ => sum_le_sum fun j hj => row_cost hR (mem_Icc.mp hj).1 i
    _ = (k:ℚ)*10 + ∑ v ∈ Ico s t, ∑ i, ∑ j ∈ Icc 1 k, cost i (v/R) j := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      rw [←mul_sum,unit_total]
      congr 1
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro i _; exact sum_comm
    _ ≤ (k:ℚ)*10 + ∑ _v ∈ Ico s t, (199/200:ℚ) := add_le_add le_rfl (sum_le_sum cell)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]

#print axioms row_cost
#print axioms volume
end MultiVisit
