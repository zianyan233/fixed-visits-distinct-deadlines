import Clock

/-! A fully discrete overload count for the eight arithmetic bands. -/
namespace MultiVisit
open Finset

abbrev NSet := Finset ℕ
abbrev ScheduleSet := Finset (ℕ × ℕ)

def period (i : Fin 8) := 18*(band i).c/(band i).w

def residues : Fin 8 → NSet
  | 0 => {0}
  | 1 => {0}
  | 2 => {1}
  | 3 => {3,5}
  | 4 => {1}
  | 5 => {1}
  | 6 => {1}
  | 7 => {7,13}

lemma codes : ∀ i : Fin 8, 0 < period i ∧
    (residues i).card = (band i).c ∧ period i * (band i).w = 18 * (band i).c := by
  decide +kernel

lemma ap_inj {a b l k : ℕ} (ha : l ≤ a) (hb : l ≤ b) (hk : 0 < k)
    (hq : (a-l)/k = (b-l)/k) (hm : a%k=b%k) : a=b := by
  have sep (x y : ℕ) (xl : l ≤ x) (xy : x/k < y/k)
      (ym : x%k=y%k) : (x-l)/k < (y-l)/k := by
    have h := Nat.mul_le_mul_left k (show x/k+1 ≤ y/k from xy)
    rw [Nat.mul_add,Nat.mul_one] at h
    have d : x-l+k ≤ y-l := by
      have hx := Nat.div_add_mod x k
      have hy := Nat.div_add_mod y k
      omega
    have g := Nat.div_le_div_right (c:=k) d
    rwa [Nat.add_div_right _ hk] at g
  rcases lt_trichotomy (a/k) (b/k) with h|h|h
  · exact False.elim ((sep a b ha h hm).ne hq)
  · have ha' := Nat.div_add_mod a k
    have hb' := Nat.div_add_mod b k
    rw [h,hm] at ha'; exact ha'.symm.trans hb'
  · exact False.elim ((sep b a hb h hm.symm).ne hq.symm)

theorem lattice (i : Fin 8) (D : NSet) {l u : ℕ} (h : ∀ d ∈ D,
    l ≤ d ∧ d ≤ u ∧ d % period i ∈ residues i) :
    (D.card:ℚ) ≤ (band i).c + ((band i).w:ℚ)/18 * ((u-l:ℕ):ℚ) := by
  obtain ⟨hk,hc,hw⟩ := codes i
  let k := period i
  have size : D.card ≤ ((u-l)/k+1) * (band i).c := by
    have t : D.card ≤ (range ((u-l)/k+1) ×ˢ residues i).card := by
      refine card_le_card_of_injOn (fun d => ((d-l)/k,d%k)) ?_ ?_
      · intro d hd
        obtain ⟨_,b,e⟩ := h d hd
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Nat.sub_le_sub_right b l))),e⟩
      · intro a ha b hb p
        exact ap_inj (h a ha).1 (h b hb).1 hk (congrArg Prod.fst p) (congrArg Prod.snd p)
    rwa [card_product,card_range,hc] at t
  have exactCount : 18*D.card ≤ 18*(band i).c+(band i).w*(u-l) := by
    have x : 18*D.card ≤ 18*(((u-l)/k+1)*(band i).c) := Nat.mul_le_mul_left _ size
    calc
      _ ≤ _ := x
      _ = 18*(band i).c + (band i).w*(k*((u-l)/k)) := by
        have hkw : k * (band i).w = 18 * (band i).c := hw
        rw [show 18*(((u-l)/k+1)*(band i).c) =
          18*(band i).c + (k*((u-l)/k))*(band i).w by
            rw [mul_right_comm k, hkw]; ring]
        ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  have xx : (18:ℚ)*D.card ≤ 18*(band i).c+(band i).w*((u-l:ℕ):ℚ) := by
    exact_mod_cast exactCount
  linarith only [xx]

#print axioms lattice
end MultiVisit
