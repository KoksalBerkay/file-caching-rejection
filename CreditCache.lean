/-
# A sharp deterministic bound for online file caching with rejection
Köksal Berkay Denktaş
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
noncomputable section
namespace CreditCache
open Classical

variable {F : Type*} [DecidableEq F]

/-- Every file can fit individually. Units of capacity are integral. -/
structure Model (F : Type*) where
  capacity : ℕ
  positive : 0 < capacity
  size : F → ℕ
  size_pos : ∀ f, 0 < size f
  size_le : ∀ f, size f ≤ capacity
  price : F → ℝ
  price_nonneg : ∀ f, 0 ≤ price f

structure Req (F : Type*) where
  file : F
  penalty : ℝ
  nonneg : 0 ≤ penalty

structure State (F : Type*) where
  stock : Finset F
  credit : F → ℝ

variable (P : Model F)

def vol (A : Finset F) : ℕ := ∑ g ∈ A, P.size g

omit [DecidableEq F] in
@[simp] theorem vol_empty : vol P ∅ = 0 := by simp [vol]

omit [DecidableEq F] in
theorem vol_mono {A B : Finset F} (h : A ⊆ B) : vol P A ≤ vol P B := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem vol_insert {A : Finset F} {f : F} (hf : f ∉ A) :
    vol P (insert f A) = vol P A + P.size f := by
  simp [vol, Finset.sum_insert, hf, Nat.add_comm]

def factor : ℝ := 2 * P.capacity + 1

omit [DecidableEq F] in
theorem le_factor : 2 ≤ factor P := by
  unfold factor
  have hh : (1 : ℝ) ≤ P.capacity := by exact_mod_cast P.positive
  linarith

def Good (x : State F) : Prop :=
  vol P x.stock ≤ P.capacity ∧
  ∀ f, 0 ≤ x.credit f ∧ x.credit f ≤ P.price f

def initial : State F := ⟨∅, fun _ => 0⟩

omit [DecidableEq F] in
theorem initial_good : Good P (initial : State F) := by
  unfold Good initial
  simp [P.price_nonneg]

def buyCost (S T : Finset F) (r : Req F) : ℝ :=
  if r.file ∈ T ∧ r.file ∉ S then P.price r.file else 0

def rentCost (T : Finset F) (r : Req F) : ℝ :=
  if r.file ∈ T then 0 else r.penalty

/-- At the service instant, a successful request is in the cache.
    Every new cached file must be the current requested file. -/
def Legal (S T : Finset F) (r : Req F) (b : ℝ) : Prop :=
  T ⊆ insert r.file S ∧ vol P T ≤ P.capacity ∧
  buyCost P S T r + rentCost T r ≤ b

section Potential
variable [Fintype F]

def point (x : State F) (O : Finset F) (g : F) : ℝ :=
  factor P * (if g ∈ O then P.price g else x.credit g) -
    (if g ∈ x.stock then 2 else 1) * x.credit g

def pot (x : State F) (O : Finset F) : ℝ := ∑ g : F, point P x O g

theorem pot_nonneg {x : State F} (hx : Good P x) (O : Finset F) :
    0 ≤ pot P x O := by
  unfold pot
  apply Finset.sum_nonneg
  intro g _
  have ⟨hn, hu⟩ := hx.2 g
  have hR := le_factor P
  have hb : 2 * x.credit g ≤ factor P * x.credit g :=
    mul_le_mul_of_nonneg_right hR hn
  have hc : factor P * x.credit g ≤ factor P * P.price g :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  unfold point
  split_ifs <;> linarith

theorem pot_initial : pot P (initial : State F) ∅ = 0 := by simp [pot, point, initial]

theorem pot_mono {x : State F} (hx : Good P x) {O Q : Finset F}
    (h : O ⊆ Q) : pot P x O ≤ pot P x Q := by
  unfold pot
  apply Finset.sum_le_sum
  intro g _
  unfold point
  by_cases hg : g ∈ O
  · rw [ite_eq_left hg, ite_eq_left (h hg)]
  · by_cases hq : g ∈ Q
    · rw [ite_eq_right hg, ite_eq_left hq]
      have hp := mul_le_mul_of_nonneg_left (hx.2 g).2
        (show 0 ≤ factor P by linarith [le_factor P])
      linarith
    · rw [ite_eq_right hg, ite_eq_right hq]

/-- A sum changes only by its summand at the one updated file. -/
theorem sum_update (u v : F → ℝ) (f : F) (h : ∀ g ≠ f, u g = v g) :
    (∑ g : F, u g) - (∑ g : F, v g) = u f - v f := by
  have hm : f ∈ (Finset.univ : Finset F) := Finset.mem_univ f
  rw [← Finset.sum_erase_add _ u hm, ← Finset.sum_erase_add _ v hm]
  have hs : ∑ g ∈ (Finset.univ : Finset F).erase f, u g =
      ∑ g ∈ (Finset.univ : Finset F).erase f, v g := by
    exact Finset.sum_congr rfl fun g hg => h g (Finset.mem_erase.mp hg).1
  rw [hs]; ring

theorem pot_buy {x : State F} (hx : Good P x) {O T : Finset F} {r : Req F}
    (hsub : T ⊆ insert r.file O) :
    pot P x T ≤ pot P x O + factor P * buyCost P O T r := by
  by_cases ht : r.file ∈ T
  · by_cases ho : r.file ∈ O
    · simpa [buyCost, ht, ho] using (pot_mono P hx
        (show T ⊆ O by simpa [Finset.insert_eq_of_mem ho] using hsub))
    · have hΔ : pot P x (insert r.file O) - pot P x O =
          factor P * (P.price r.file - x.credit r.file) := by
        unfold pot
        rw [sum_update _ _ r.file (fun g hg => by simp [point, hg])]
        simp [point, ho]
        ring
      have hh := pot_mono P hx hsub
      have hn := mul_nonneg (show 0 ≤ factor P by linarith [le_factor P])
        ((hx.2 r.file).1)
      simp [buyCost, ht, ho]
      linarith
  · have hh : T ⊆ O := by
      intro g hg
      rcases Finset.mem_insert.mp (hsub hg) with h | h
      · exact False.elim (ht (h ▸ hg))
      · exact h
    simpa [buyCost, ht] using pot_mono P hx hh
end Potential

/-- Only the requested, absent file acquires savings. -/
def grow (x : State F) (f : F) (d : ℝ) : State F :=
  ⟨x.stock, fun g => if g = f then x.credit g + d else x.credit g⟩

@[simp] theorem grow_credit (x : State F) (f : F) (d : ℝ) :
    (grow x f d).credit f = x.credit f + d := by simp [grow]

theorem good_grow {x : State F} (hx : Good P x) {f : F} {d : ℝ}
    (hd : 0 ≤ d) (hu : x.credit f + d ≤ P.price f) :
    Good P (grow x f d) := by
  refine ⟨hx.1, ?_⟩
  · intro g
    by_cases h : g = f
    · subst g
      simpa using And.intro (add_nonneg (hx.2 f).1 hd) hu
    · simpa [grow, h] using hx.2 g

def addFile (x : State F) (f : F) : State F := ⟨insert f x.stock, x.credit⟩

theorem good_addFile {x : State F} (hx : Good P x) {f : F}
    (hf : f ∉ x.stock) (hfit : vol P x.stock + P.size f ≤ P.capacity) :
    Good P (addFile x f) := by
  exact ⟨by simpa [addFile, vol_insert P hf] using hfit, hx.2⟩

def bill (O : Finset F) (f : F) (d : ℝ) : ℝ := if f ∈ O then 0 else d

@[simp] theorem bill_zero (O : Finset F) (f : F) : bill O f 0 = 0 := by
  simp [bill]

theorem bill_add (O : Finset F) (f : F) (p q : ℝ) :
    bill O f (p+q) = bill O f p + bill O f q := by
  by_cases hf : f ∈ O <;> simp [bill, hf]

theorem bill_mono (O : Finset F) (f : F) {p q : ℝ} (h : p ≤ q) :
    bill O f p ≤ bill O f q := by
  by_cases hf : f ∈ O <;> simp [bill, hf, h]

section MovesPotential
variable [Fintype F]

theorem grow_charge (x : State F) (f : F) (d : ℝ) (O : Finset F)
    (hf : f ∉ x.stock) :
    d + pot P (grow x f d) O = pot P x O + factor P * bill O f d := by
  have hh : pot P (grow x f d) O - pot P x O =
      point P (grow x f d) O f - point P x O f :=
    sum_update _ _ _ (by intro g hg; by_cases h : g ∈ x.stock <;> simp [point, grow, hg, h])
  by_cases ht : f ∈ O
  · simp [point, grow, bill, hf, ht] at hh ⊢
    linarith
  · simp [point, grow, bill, hf, ht] at hh ⊢
    nlinarith only [hh]

theorem addFile_charge (x : State F) (f : F) (O : Finset F)
    (hf : f ∉ x.stock) (hc : x.credit f = P.price f) :
    P.price f + pot P (addFile x f) O = pot P x O := by
  have hh : pot P (addFile x f) O - pot P x O =
      point P (addFile x f) O f - point P x O f :=
    sum_update _ _ _ (by intro g hg; simp [point, addFile, hg])
  simp [point, addFile, hf, hc] at hh ⊢
  linarith
end MovesPotential

/-- All current residents lose credit at the rate given by their size.
    A resident is removed exactly when its credit reaches zero. -/
def afterCredit (x : State F) (t : ℝ) (g : F) : ℝ :=
  if g ∈ x.stock then x.credit g - (P.size g : ℝ) * t else x.credit g

def drain (x : State F) (t : ℝ) : State F :=
  ⟨x.stock.filter (fun g => 0 < afterCredit P x t g), afterCredit P x t⟩

theorem drain_sub (x : State F) (t : ℝ) : (drain P x t).stock ⊆ x.stock :=
  Finset.filter_subset _ _

theorem drain_other (x : State F) (t : ℝ) (f : F) (hf : f ∉ x.stock) :
    (drain P x t).credit f = x.credit f := by simp [drain, afterCredit, hf]

theorem good_drain {x : State F} (hx : Good P x) {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ g ∈ x.stock, (P.size g : ℝ) * t ≤ x.credit g) :
    Good P (drain P x t) := by
  refine ⟨(vol_mono P (drain_sub P x t)).trans hx.1, ?_⟩
  · intro g
    by_cases hg : g ∈ x.stock
    · simp [drain, afterCredit, hg]
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (P.size g)) ht
      exact ⟨hn g hg, by linarith [(hx.2 g).2]⟩
    · simpa [drain, afterCredit, hg] using hx.2 g

theorem vol_split (S O : Finset F) :
    vol P S = vol P (S \ O) + vol P (S ∩ O) := by
  have hd : Disjoint (S \ O) (S ∩ O) := by
    refine Finset.disjoint_left.mpr ?_
    intro g hg hg'
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_inter.mp hg').2
  have hh : (S \ O) ∪ (S ∩ O) = S := by
    ext g
    by_cases h : g ∈ O <;> simp
  simpa [vol, hh] using (Finset.sum_union (f := P.size) hd)

theorem volume_inequality (A O : Finset F) (f : F) (hf : f ∉ A)
    (hc : vol P O ≤ P.capacity) (hov : P.capacity < vol P A + P.size f) :
    2 * (vol P A : ℝ) + P.size f ≤ factor P *
      ((vol P (A \ O) : ℝ) + bill O f (P.size f)) := by
  let S := insert f A
  have hs : vol P S = vol P A + P.size f := vol_insert P hf
  have hi : vol P (S ∩ O) ≤ P.capacity := (vol_mono P Finset.inter_subset_right).trans hc
  have hfull := vol_split P S O
  have hgap : P.capacity + 1 ≤ vol P S := by omega
  have hx : (1:ℝ) ≤ (vol P A : ℝ) + P.size f - P.capacity := by
    rw [hs] at hgap
    have hh : (P.capacity : ℝ) + 1 ≤ (vol P A : ℝ) + P.size f := by exact_mod_cast hgap
    linarith
  have hd : (vol P A : ℝ) + P.size f - P.capacity ≤ vol P (S \ O) := by
    have hh : vol P A + P.size f ≤ vol P (S \ O) + P.capacity := by omega
    have hh' : (vol P A : ℝ) + P.size f ≤ (vol P (S \ O) : ℝ) + P.capacity := by
      exact_mod_cast hh
    linarith
  have hdiff : (vol P (S \ O) : ℝ) =
      (vol P (A \ O) : ℝ) + bill O f (P.size f) := by
    by_cases h : f ∈ O
    · have he : S \ O = A \ O := by ext g; by_cases e : g = f <;> simp [S, e, h]
      simp [he, bill, h]
    · have he : S \ O = insert f (A \ O) := by
        ext g; by_cases e : g = f <;> simp [S, e, h]
      have hn : f ∉ A \ O := fun p => hf (Finset.mem_sdiff.mp p).1
      simp [he, vol_insert P hn, bill, h]
  rw [← hdiff]
  have hR := le_factor P
  have hpos : (1:ℝ) ≤ P.size f := by exact_mod_cast P.size_pos f
  let x : ℝ := (vol P A : ℝ) + P.size f - P.capacity
  have hmul := mul_nonneg (show 0 ≤ factor P - 2 by linarith)
    (sub_nonneg.mpr (show 1 ≤ x from hx))
  have hh : 2 * (vol P A : ℝ) + P.size f ≤ factor P * x := by
    dsimp [factor,x] at hmul ⊢
    nlinarith only [hmul,hpos]
  exact hh.trans (mul_le_mul_of_nonneg_left (show x ≤ (vol P (S \ O) : ℝ) from hd) (by linarith))


theorem drain_point {x : State F} {t : ℝ} (O : Finset F) (g : F)
    (hn : ∀ a ∈ x.stock, (P.size a : ℝ) * t ≤ x.credit a) :
    point P (drain P x t) O g - point P x O g =
      if g ∈ x.stock then
        2 * ((P.size g : ℝ) * t) - factor P * bill O g ((P.size g : ℝ) * t)
      else 0 := by
  by_cases hg : g ∈ x.stock
  · have hq : (drain P x t).credit g = x.credit g - (P.size g : ℝ) * t := by
      simp [drain, afterCredit, hg]
    by_cases hpos : 0 < x.credit g - (P.size g : ℝ) * t
    · have hkeep : g ∈ (drain P x t).stock := Finset.mem_filter.mpr ⟨hg, by simpa [afterCredit, hg] using hpos⟩
      by_cases ho : g ∈ O <;> simp [point, hg, ho, hkeep, hq, bill] <;> ring
    · have hzero : (drain P x t).credit g = 0 := by
        exact hq.trans (le_antisymm (le_of_not_gt hpos) (sub_nonneg.mpr (hn g hg)))
      have hkeep : g ∉ (drain P x t).stock := fun h => hpos (by simpa [afterCredit, hg] using (Finset.mem_filter.mp h).2)
      have he : x.credit g = (P.size g : ℝ) * t := by linarith
      by_cases ho : g ∈ O <;> simp [point, hg, ho, hkeep, hzero, he, bill]
  · have hkeep : g ∉ (drain P x t).stock := fun h => hg (drain_sub P x t h)
    simp [point, hg, hkeep, drain_other P x t g hg]

omit [DecidableEq F] in
theorem size_times (S : Finset F) (t : ℝ) :
    (∑ g ∈ S, (P.size g : ℝ) * t) = (vol P S : ℝ) * t := by
  unfold vol
  rw [← Finset.sum_mul, Nat.cast_sum]

theorem outside_times (S O : Finset F) (t : ℝ) :
    (∑ g ∈ S, bill O g ((P.size g : ℝ) * t)) = (vol P (S \ O) : ℝ) * t := by
  have he : S.filter (fun g => g ∉ O) = S \ O := by ext g; simp
  rw [← he, ← size_times P, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g ∈ O <;> simp [bill, hg]

section DrainCharge
variable [Fintype F]

theorem drain_pot {x : State F} {t : ℝ} (O : Finset F)
    (hn : ∀ a ∈ x.stock, (P.size a : ℝ) * t ≤ x.credit a) :
    pot P (drain P x t) O - pot P x O =
      2 * ((vol P x.stock : ℝ) * t) -
        factor P * ((vol P (x.stock \ O) : ℝ) * t) := by
  unfold pot
  rw [← Finset.sum_sub_distrib]
  simp_rw [drain_point P O _ hn]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun g => g ∈ x.stock) = x.stock := by ext g; simp
  rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, size_times P,
    ← Finset.mul_sum, outside_times P]

theorem drain_charge {x : State F} {t : ℝ} (O : Finset F) (f : F)
    (hn : ∀ a ∈ x.stock, (P.size a : ℝ) * t ≤ x.credit a)
    (hf : f ∉ x.stock) (hc : vol P O ≤ P.capacity)
    (hov : P.capacity < vol P x.stock + P.size f) (ht : 0 ≤ t) :
    (P.size f : ℝ) * t + pot P (drain P x t) O ≤
      pot P x O + factor P * bill O f ((P.size f : ℝ) * t) := by
  have hi := mul_le_mul_of_nonneg_right (volume_inequality P x.stock O f hf hc hov) ht
  have h := drain_pot P O hn
  by_cases ho : f ∈ O <;> simp only [bill, ho, ite_true, ite_false] at hi ⊢ <;> nlinarith
end DrainCharge

def residentRatios (x : State F) : Finset ℝ :=
  x.stock.image (fun g => x.credit g / (P.size g : ℝ))

omit [DecidableEq F] in
theorem ratio_nonempty {x : State F} (h : x.stock.Nonempty) :
    (residentRatios P x).Nonempty := h.image _

def nextZero (x : State F) : ℝ :=
  if h : x.stock.Nonempty then (residentRatios P x).min' (ratio_nonempty P h) else 0

omit [DecidableEq F] in
theorem nextZero_attained {x : State F} (h : x.stock.Nonempty) :
    ∃ g ∈ x.stock, nextZero P x = x.credit g / (P.size g : ℝ) := by
  unfold nextZero
  rw [dite_eq_left h]
  obtain ⟨g, hg, e⟩ := Finset.mem_image.mp (Finset.min'_mem (residentRatios P x) (ratio_nonempty P h))
  exact ⟨g, hg, e.symm⟩

omit [DecidableEq F] in
theorem nextZero_le {x : State F} {g : F} (hg : g ∈ x.stock) :
    nextZero P x ≤ x.credit g / (P.size g : ℝ) := by
  unfold nextZero
  rw [dite_eq_left (show x.stock.Nonempty from ⟨g,hg⟩)]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

omit [DecidableEq F] in
theorem cast_size_pos (f : F) : 0 < (P.size f : ℝ) := by exact_mod_cast P.size_pos f

omit [DecidableEq F] in
theorem nextZero_nonneg {x : State F} (hx : Good P x) (h : x.stock.Nonempty) :
    0 ≤ nextZero P x := by
  obtain ⟨g,hg,e⟩ := nextZero_attained P h
  rw [e]; exact div_nonneg (hx.2 g).1 (cast_size_pos P g).le

omit [DecidableEq F] in
theorem over_nonempty {x : State F} {f : F} (h : P.capacity < vol P x.stock + P.size f) :
    x.stock.Nonempty := by
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty] at hn
  rw [hn, vol_empty, zero_add] at h
  exact (not_lt_of_ge (P.size_le f)) h

def usedTime (f : F) (x : State F) (b : ℝ) : ℝ :=
  min (b / (P.size f : ℝ)) (nextZero P x)

def room (f : F) : ℕ → State F → ℝ → State F × ℝ
  | 0, x, b => (x,b)
  | fuel+1, x, b =>
      if vol P x.stock + P.size f ≤ P.capacity ∨ b ≤ 0 then (x,b) else
        let t := usedTime P f x b
        let x' := drain P x t
        let b' := b - (P.size f : ℝ)*t
        if b' ≤ 0 then (x',b') else room f fuel x' b'

theorem drain_card {x : State F} (h : x.stock.Nonempty) :
    (drain P x (nextZero P x)).stock.card < x.stock.card := by
  obtain ⟨g,hg,e⟩ := nextZero_attained P h
  have hz : afterCredit P x (nextZero P x) g = 0 := by
    simp only [afterCredit, ite_eq_left hg, e]
    have hn := (cast_size_pos P g).ne'
    field_simp
    ring
  have hn : g ∉ (drain P x (nextZero P x)).stock := by simp [drain, hz]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨drain_sub P x _, ?_⟩
  intro hh
  exact hn (hh.symm ▸ hg)

omit [DecidableEq F] in
theorem usedTime_nonneg {f : F} {x : State F} {b : ℝ} (hx : Good P x)
    (hb : 0 ≤ b) (h : x.stock.Nonempty) : 0 ≤ usedTime P f x b :=
  le_min (div_nonneg hb (cast_size_pos P f).le) (nextZero_nonneg P hx h)

omit [DecidableEq F] in
theorem usedTime_le {f : F} {x : State F} {b : ℝ} :
    (P.size f : ℝ) * usedTime P f x b ≤ b := by
  rw [mul_comm]; apply (le_div_iff₀ (cast_size_pos P f)).mp
  exact min_le_left _ _

omit [DecidableEq F] in
theorem usedTime_resident {f : F} {x : State F} {b : ℝ} :
    ∀ g ∈ x.stock, (P.size g : ℝ) * usedTime P f x b ≤ x.credit g := by
  intro g hg
  rw [mul_comm]; apply (le_div_iff₀ (cast_size_pos P g)).mp
  exact (min_le_right _ _).trans (nextZero_le P hg)

omit [DecidableEq F] in
theorem usedTime_full {f : F} {x : State F} {b : ℝ}
    (h : 0 < b - (P.size f : ℝ)*usedTime P f x b) :
    usedTime P f x b = nextZero P x := by
  have hlt : usedTime P f x b < b / (P.size f : ℝ) := by
    apply (lt_div_iff₀ (cast_size_pos P f)).mpr
    rw [mul_comm]
    linarith
  apply min_eq_right
  by_contra he
  rw [usedTime, min_eq_left (le_of_lt (lt_of_not_ge he))] at hlt
  exact (lt_irrefl _) hlt

section RoomProof
variable [Fintype F]

structure RoomOK (f : F) (x : State F) (b : ℝ) (O : Finset F)
    (out : State F × ℝ) : Prop where
  good : Good P out.1
  subset : out.1.stock ⊆ x.stock
  saved : out.1.credit f = x.credit f
  left_nonneg : 0 ≤ out.2
  left_le : out.2 ≤ b
  stopped : vol P out.1.stock + P.size f ≤ P.capacity ∨ out.2 = 0
  amortized : b - out.2 + pot P out.1 O ≤
    pot P x O + factor P * bill O f (b - out.2)

theorem room_spec (f : F) (O : Finset F) (hO : vol P O ≤ P.capacity)
    (fuel : ℕ) {x : State F} {b : ℝ} (hb : 0 ≤ b) (hx : Good P x)
    (hf : f ∉ x.stock) (hc : x.stock.card ≤ fuel) :
    RoomOK P f x b O (room P f fuel x b) := by
  induction fuel generalizing x b with
  | zero =>
    have hempty : x.stock = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [room]
    refine ⟨hx, Finset.Subset.rfl, rfl, hb, le_rfl, Or.inl ?_, ?_⟩
    · simpa [hempty] using P.size_le f
    · simp
  | succ n ih =>
    rw [room]
    by_cases hstop : vol P x.stock + P.size f ≤ P.capacity ∨ b ≤ 0
    · rw [ite_eq_left hstop]
      exact ⟨hx, Finset.Subset.rfl, rfl, hb, le_rfl,
        hstop.imp_right (fun h => le_antisymm h hb), by simp⟩
    rw [ite_eq_right hstop]
    let t := usedTime P f x b
    let spent := (P.size f : ℝ) * t
    let mid := drain P x t
    let left := b-spent
    change RoomOK P f x b O (if left ≤ 0 then (mid,left) else room P f n mid left)
    have hov : P.capacity < vol P x.stock + P.size f := lt_of_not_ge (fun h => hstop (Or.inl h))
    have hne := over_nonempty P hov
    have ht : 0 ≤ t := usedTime_nonneg P hx hb hne
    have hs : 0 ≤ spent := mul_nonneg (cast_size_pos P f).le ht
    have hb' : 0 ≤ left := sub_nonneg.mpr (usedTime_le P)
    have hg' : Good P mid := good_drain P hx ht (usedTime_resident P)
    have hs' : mid.stock ⊆ x.stock := drain_sub P x t
    have hf' : f ∉ mid.stock := fun h => hf (hs' h)
    have heq : mid.credit f = x.credit f := drain_other P x t f hf
    have hcharge : spent + pot P mid O ≤ pot P x O + factor P * bill O f spent :=
      drain_charge P O f (usedTime_resident P) hf hO hov ht
    by_cases he : left ≤ 0
    · rw [ite_eq_left he]
      have hzero : left = 0 := le_antisymm he hb'
      have hspent : b - left = spent := by dsimp [left]; ring
      exact ⟨hg', hs', heq, hb', by dsimp [left]; linarith,
        Or.inr hzero, by simpa only [hspent] using hcharge⟩
    rw [ite_eq_right he]
    have ht' : t = nextZero P x := usedTime_full P (lt_of_not_ge he)
    have hc' : mid.stock.card ≤ n := by
      have hh : mid.stock.card < x.stock.card := by
        dsimp [mid]
        rw [ht']
        exact drain_card P hne
      omega
    let res := room P f n mid left
    have hp : RoomOK P f mid left O res := ih hb' hg' hf' hc'
    refine ⟨hp.good, hp.subset.trans hs', hp.saved.trans heq, hp.left_nonneg,
      hp.left_le.trans (by dsimp [left]; linarith), hp.stopped, ?_⟩
    change b - res.2 + pot P res.1 O ≤ pot P x O + factor P * bill O f (b - res.2)
    have ha : spent + (left-res.2) = b-res.2 := by dsimp [left]; ring
    calc
      b - res.2 + pot P res.1 O =
        spent + (left - res.2 + pot P res.1 O) := by rw [← ha, add_assoc]
      _ ≤ spent + (pot P mid O + factor P * bill O f (left - res.2)) :=
        by linarith only [hp.amortized]
      _ ≤ (pot P x O + factor P * bill O f spent) +
          factor P * bill O f (left - res.2) := by linarith only [hcharge]
      _ = pot P x O + factor P * bill O f (b - res.2) := by
        rw [add_assoc, ← mul_add, ← bill_add, ha]
end RoomProof

def step (x : State F) (r : Req F) : State F × ℝ :=
  if r.file ∈ x.stock then (x,0) else
    let d := P.price r.file - x.credit r.file
    if r.penalty < d then (grow x r.file r.penalty, r.penalty) else
      let y := grow x r.file d
      let z := room P r.file y.stock.card y (r.penalty-d)
      if vol P z.1.stock + P.size r.file ≤ P.capacity then
        (addFile z.1 r.file, P.price r.file)
      else (z.1,r.penalty)

section StepProof
variable [Fintype F]

structure StepOK (x : State F) (r : Req F) (O : Finset F) (out : State F × ℝ) : Prop where
  good : Good P out.1
  legal : Legal P x.stock out.1.stock r out.2
  amortized : out.2 + pot P out.1 O ≤ pot P x O + factor P * bill O r.file r.penalty

theorem step_spec (r : Req F) {x : State F} (hx : Good P x)
    (O : Finset F) (hO : vol P O ≤ P.capacity) :
    StepOK P x r O (step P x r) := by
  unfold step
  by_cases hh : r.file ∈ x.stock
  · rw [ite_eq_left hh]
    refine ⟨hx, ⟨?_,hx.1,by simp [buyCost,rentCost,hh]⟩, ?_⟩
    · exact Finset.subset_insert _ _
    · have hp : 0 ≤ bill O r.file r.penalty :=
        by by_cases h : r.file ∈ O <;> simp [bill, h, r.nonneg]
      have ht := mul_nonneg (show 0 ≤ factor P by linarith [le_factor P]) hp
      dsimp; linarith
  rw [ite_eq_right hh]
  let d := P.price r.file - x.credit r.file
  change StepOK P x r O (if r.penalty < d then (grow x r.file r.penalty, r.penalty)
    else let y := grow x r.file d
         let z := room P r.file y.stock.card y (r.penalty-d)
         if vol P z.1.stock + P.size r.file ≤ P.capacity then
             (addFile z.1 r.file, P.price r.file) else (z.1,r.penalty))
  by_cases hp : r.penalty < d
  · rw [ite_eq_left hp]
    have hbon : x.credit r.file + r.penalty ≤ P.price r.file := by dsimp [d] at hp; linarith
    refine ⟨good_grow P hx r.nonneg hbon, ⟨?_, hx.1, ?_⟩, ?_⟩
    · exact Finset.subset_insert _ _
    · simp [buyCost, rentCost, grow, hh]
    · exact (grow_charge P x r.file r.penalty O hh).le
  rw [ite_eq_right hp]
  let y := grow x r.file d
  let z := room P r.file y.stock.card y (r.penalty-d)
  change StepOK P x r O (if vol P z.1.stock + P.size r.file ≤ P.capacity then
      (addFile z.1 r.file, P.price r.file) else (z.1,r.penalty))
  have hs : 0 ≤ d := sub_nonneg.mpr (hx.2 r.file).2
  have he : x.credit r.file + d = P.price r.file := by dsimp [d]; ring
  have hy : Good P y := good_grow P hx hs he.le
  have hroom : RoomOK P r.file y (r.penalty-d) O z :=
    room_spec P r.file O hO y.stock.card (sub_nonneg.mpr (le_of_not_gt hp)) hy hh le_rfl
  have hsub : z.1.stock ⊆ x.stock := hroom.subset
  have hn : r.file ∉ z.1.stock := fun h => hh (hsub h)
  have hc : z.1.credit r.file = P.price r.file := by
    rw [hroom.saved, grow_credit]; exact he
  have hgrow : d + pot P y O = pot P x O + factor P * bill O r.file d :=
    grow_charge P x r.file d O hh
  have hamort : r.penalty-z.2 + pot P z.1 O ≤
      pot P x O + factor P * bill O r.file r.penalty := by
    have htotal :
        bill O r.file d + bill O r.file (r.penalty - d - z.2) =
          bill O r.file (r.penalty - z.2) := by rw [← bill_add]; congr 1; ring
    have htmp := hroom.amortized
    have horder := mul_le_mul_of_nonneg_left
      (bill_mono O r.file (show r.penalty - z.2 ≤ r.penalty by linarith [hroom.left_nonneg]))
      (show 0 ≤ factor P by linarith [le_factor P])
    calc
      r.penalty-z.2 + pot P z.1 O
        ≤ (pot P x O + factor P * bill O r.file d) +
          factor P * bill O r.file (r.penalty-d-z.2) := by linarith only [hgrow, htmp]
      _ = pot P x O + factor P * bill O r.file (r.penalty-z.2) := by
        rw [add_assoc, ← mul_add, htotal]
      _ ≤ pot P x O + factor P * bill O r.file r.penalty := by linarith only [horder]
  by_cases hfit : vol P z.1.stock + P.size r.file ≤ P.capacity
  · rw [ite_eq_left hfit]
    refine ⟨good_addFile P hroom.good hn hfit, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (hsub h))
    · simpa [addFile, vol_insert P hn] using hfit
    · simp [addFile, buyCost, rentCost, hh]
    · have hac := addFile_charge P z.1 r.file O hn hc
      have hd : 0 ≤ r.penalty-z.2 := by linarith [hroom.left_le]
      linarith only [hamort, hac, hd]
  rw [ite_eq_right hfit]
  have hzero : z.2 = 0 := hroom.stopped.resolve_left hfit
  exact ⟨hroom.good, ⟨hsub.trans (Finset.subset_insert _ _),hroom.good.1,
    by simp [buyCost,rentCost,hn]⟩, by simpa [hzero] using hamort⟩
end StepProof

/-- A legal comparator run starts in the given cache and follows the requests. -/
inductive Execution : Finset F → List (Req F) → ℝ → Prop where
  | nil (S : Finset F) : Execution S [] 0
  | cons {S T : Finset F} {r : Req F} {rs : List (Req F)} {b c : ℝ}
      (hl : Legal P S T r b) (he : Execution T rs c) : Execution S (r :: rs) (b+c)

def run (x : State F) : List (Req F) → State F × ℝ
  | [] => (x,0)
  | r :: rs =>
    let head := step P x r
    let tail := run head.1 rs
    (tail.1, head.2 + tail.2)

section SequenceProof
variable [Fintype F]

theorem step_comparison {x : State F} (hx : Good P x) {O T : Finset F}
    {r : Req F} {b : ℝ} (h : Legal P O T r b) :
    (step P x r).2 + pot P (step P x r).1 T ≤
      pot P x O + factor P * b := by
  have ha := (step_spec P r hx T h.2.1).amortized
  have hb := pot_buy P hx h.1
  have hh := mul_le_mul_of_nonneg_left h.2.2
    (show 0 ≤ factor P by linarith [le_factor P])
  change (step P x r).2 + pot P (step P x r).1 T ≤
    pot P x O + factor P * b
  change _ ≤ _ + factor P * rentCost T r at ha
  rw [mul_add] at hh
  linarith only [ha,hb,hh]

theorem run_good (rs : List (Req F)) {x : State F} (hx : Good P x) :
    Good P (run P x rs).1 := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    have h := step_spec P r hx ∅ (by simp)
    exact ih h.good

theorem run_bound {O : Finset F} {rs : List (Req F)} {b : ℝ}
    (ho : Execution P O rs b) {x : State F} (hx : Good P x) :
    (run P x rs).2 ≤ pot P x O + factor P * b := by
  induction ho generalizing x with
  | nil S =>
    have h := pot_nonneg P hx S
    simpa [run] using h
  | @cons S T r rs p c hl he ih =>
    let a := step P x r
    have hh : a.2 + pot P a.1 T ≤ pot P x S + factor P * p :=
      step_comparison P hx hl
    have hg : Good P a.1 := (step_spec P r hx T hl.2.1).good
    have ht := ih hg
    change a.2 + (run P a.1 rs).2 ≤ pot P x S + factor P * (p+c)
    linarith only [hh, ht]

/-- Every legal offline execution from the empty cache is a comparator.
    The input may be any finite list with arbitrary nonnegative real penalties. -/
theorem competitive {rs : List (Req F)} {b : ℝ} (h : Execution P ∅ rs b) :
    (run P initial rs).2 ≤ (2 * (P.capacity : ℝ) + 1) * b := by
  simpa [pot_initial, factor] using run_bound P h (initial_good P)

end SequenceProof

/-! ## Deterministic policies and finite histories -/

inductive History (S : Finset F) : List (Req F) → Finset F → ℝ → Prop where
  | nil : History S [] S 0
  | push {h : List (Req F)} {A B : Finset F} {a b : ℝ} {r : Req F}
      (hh : History S h A a) (hle : Legal P A B r b) :
      History S (r :: h) B (a+b)

theorem history_to_execution {S T : Finset F} {h : List (Req F)} {b : ℝ}
    (hh : History P S h T b) {rs : List (Req F)} {e : ℝ}
    (tail : Execution P T rs e) : Execution P S (h.reverse ++ rs) (b+e) := by
  induction hh generalizing rs e with
  | nil => simpa using tail
  | @push h' O T c d r h₀ h₁ ih =>
    simpa [List.reverse_cons, List.append_assoc, add_assoc] using ih (.cons h₁ tail)

structure Policy (I : Model F) where
  cache : List (Req F) → Finset F
  toll : List (Req F) → Req F → ℝ
  empty : cache [] = ∅
  legal : ∀ h r, Legal I (cache h) (cache (r::h)) r (toll h r)

def total (A : Policy P) : List (Req F) → ℝ
  | [] => 0
  | r :: h => total A h + A.toll h r

def Competitive (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∃ (A : Policy P) (K : ℝ), 0 ≤ K ∧
    ∀ {h T c}, History P ∅ h T c → total P A h ≤ ρ*c+K

theorem legal_nonneg {S T : Finset F} {r : Req F} {b : ℝ} (h : Legal P S T r b) :
    0 ≤ b := by
  have hh : 0 ≤ buyCost P S T r := by
    unfold buyCost; split_ifs
    · exact P.price_nonneg _
    · exact le_rfl
  have hr : 0 ≤ rentCost T r := by
    unfold rentCost; split_ifs
    · exact le_rfl
    · exact r.nonneg
  exact (add_nonneg hh hr).trans h.2.2

theorem history_nonneg {S T : Finset F} {h : List (Req F)} {b : ℝ}
    (hh : History P S h T b) : 0 ≤ b := by
  induction hh with
  | nil => exact le_rfl
  | push _ hl ih => exact add_nonneg ih (legal_nonneg P hl)

/-- A reverse list of past requests is enough to reconstruct internal state. -/
def prefixState : List (Req F) → State F
  | [] => initial
  | r :: h => (step P (prefixState h) r).1

section Prefix
variable [Fintype F]

theorem prefix_good (h : List (Req F)) : Good P (prefixState P h) := by
  induction h with
  | nil => exact initial_good P
  | cons r h ih => exact (step_spec P r ih ∅ (by simp)).good

def policy : Policy P where
  cache h := (prefixState P h).stock
  toll h r := (step P (prefixState P h) r).2
  empty := rfl
  legal h r := (step_spec P r (prefix_good P h) ∅ (by simp)).legal

omit [Fintype F] in
theorem prefix_run (x : State F) (as bs : List (Req F)) :
    run P x (as ++ bs) =
      let u := run P x as
      let v := run P u.1 bs
      (v.1,u.2+v.2) := by
  induction as generalizing x with
  | nil => simp [run]
  | cons r as ih =>
    simp [run, ih, add_assoc]

theorem policy_run (h : List (Req F)) :
    run P initial h.reverse = (prefixState P h,total P (policy P) h) := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [List.reverse_cons, prefix_run, ih]
    simp [run,prefixState,total,policy]

theorem competitive_exists {ρ : ℝ} (h : factor P ≤ ρ) : Competitive P ρ := by
  refine ⟨by linarith [le_factor P], policy P, 0, le_rfl, ?_⟩
  intro hs T b ho
  have hen : Execution P ∅ hs.reverse b := by
    simpa using history_to_execution P ho (Execution.nil (P := P) T)
  have he := competitive P hen
  rw [policy_run] at he
  change total P (policy P) hs ≤ factor P*b at he
  simpa using he.trans (mul_le_mul_of_nonneg_right h (history_nonneg P ho))

end Prefix

/-! ## The sharp lower bound: unit-size, unit-cost pages -/
namespace Lower

abbrev Pages (k : ℕ) := Fin (k+1)

def paging (k : ℕ) (hk : 0 < k) : Model (Pages k) where
  capacity := k
  positive := hk
  size := fun _ => 1
  size_pos := fun _ => by decide
  size_le := fun _ => hk
  price := fun _ => 1
  price_nonneg := fun _ => by norm_num

variable {k : ℕ} (hk : 0 < k)
local notation "I" => paging k hk

@[simp] theorem paging_vol (S : Finset (Pages k)) : vol I S = S.card := by
  simp [vol,paging]

def omitPage (f : Pages k) : Finset (Pages k) := Finset.univ.erase f

@[simp] theorem mem_omit {f g : Pages k} : g ∈ omitPage f ↔ g ≠ f := by simp [omitPage]

@[simp] theorem card_omit (f : Pages k) : (omitPage f).card = k := by
  rw [omitPage, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- Preloading a virtual warm cache can cost at most its starting size.
    Physical insertions are still limited to the currently requested page. -/
theorem cold {S T : Finset (Pages k)} {h : List (Req (Pages k))} {b : ℝ}
    (hh : History I S h T b) :
    ∃ (D : Finset (Pages k)) (c : ℝ), History I ∅ h D c ∧
      c + ((T \ D).card : ℝ) ≤ b + S.card := by
  induction hh with
  | nil => exact ⟨∅,0,.nil,by simp⟩
  | @push h' O T a p r hh hl ih =>
    obtain ⟨D,c,hc,hbudget⟩ := ih
    let V := if r.file ∈ T then insert r.file (D ∩ T) else D ∩ T
    have hv : V ⊆ T := by
      intro g hg
      by_cases h : r.file ∈ T
      · simp only [V, ite_eq_left h] at hg
        rcases Finset.mem_insert.mp hg with e | e
        · exact e.symm ▸ h
        · exact (Finset.mem_inter.mp e).2
      · simp only [V, ite_eq_right h] at hg
        exact (Finset.mem_inter.mp hg).2
    have hs : V ⊆ insert r.file D := by
      intro g hg
      by_cases h : r.file ∈ T
      · simp only [V, ite_eq_left h] at hg
        rcases Finset.mem_insert.mp hg with e | e
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp e).1)
      · simp only [V, ite_eq_right h] at hg
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp hg).1)
    have hreq : r.file ∈ V ↔ r.file ∈ T := by
      refine ⟨fun h => hv h,?_⟩
      intro hh
      simp [V,hh]
    have hdef : T \ V ⊆ O \ D := by
      intro g hg
      have ⟨hT,hV⟩ := Finset.mem_sdiff.mp hg
      have hn : g ≠ r.file := fun e => hV (e.symm ▸ hreq.mpr (e ▸ hT))
      have hD : g ∉ D := by
        intro hp
        have hI : g ∈ D ∩ T := Finset.mem_inter.mpr ⟨hp,hT⟩
        apply hV
        by_cases ht : r.file ∈ T <;> simp [V,ht,hI]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (hl.1 hT)).resolve_left hn,hD⟩
    let fee := buyCost I D V r + rentCost V r
    have hle : Legal I D V r fee :=
      ⟨hs,(vol_mono I hv).trans hl.2.1,le_rfl⟩
    refine ⟨V,c+fee,.push hc hle,?_⟩
    have hcard : ((T \ V).card : ℝ) ≤ (O \ D).card :=
      by exact_mod_cast Finset.card_le_card hdef
    have hfee : fee + ((T \ V).card : ℝ) ≤ p + (O \ D).card := by
      have hp := hl.2.2
      by_cases ht : r.file ∈ T
      · have ht' := hreq.mpr ht
        by_cases ho : r.file ∈ O
        · by_cases hd : r.file ∈ D
          · simp [fee,buyCost,rentCost,ht,ht',ho,hd] at hp ⊢
            linarith
          · have hlt : (T \ V).card < (O \ D).card := by
              apply Finset.card_lt_card
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hdef,?_⟩
              intro e
              have hm : r.file ∈ (O \ D) := Finset.mem_sdiff.mpr ⟨ho,hd⟩
              rw [← e] at hm
              exact (Finset.mem_sdiff.mp hm).2 ht'
            have hh : ((T \ V).card : ℝ) + 1 ≤ (O \ D).card := by
              exact_mod_cast hlt
            simp [fee,buyCost,rentCost,ht,ht',ho,hd,paging] at hp ⊢
            linarith
        · by_cases hd : r.file ∈ D <;>
            simp [fee,buyCost,rentCost,ht,ht',ho,hd,paging] at hp ⊢ <;> linarith
      · have ht' : r.file ∉ V := fun h => ht (hreq.mp h)
        simp [fee,buyCost,rentCost,ht,ht'] at hp ⊢
        linarith
    linarith only [hbudget,hfee]

def unitReq (f : Pages k) (p : ℝ) (hp : 0 ≤ p) : Req (Pages k) := ⟨f,p,hp⟩

theorem switch_legal {f g : Pages k} (h : f ≠ g) (p : ℝ) (hp : 0 ≤ p) :
    Legal I (omitPage f) (omitPage g) (unitReq f p hp) 1 := by
  refine ⟨?_,by rw [paging_vol,card_omit]; exact le_rfl,?_⟩
  · intro u hu
    by_cases huf : u = f
    · exact Finset.mem_insert.mpr (Or.inl huf)
    · exact Finset.mem_insert.mpr (Or.inr (mem_omit.mpr huf))
  · simp [buyCost,rentCost,unitReq,h,paging]

theorem fixed_legal (j f : Pages k) (p : ℝ) (hp : 0 ≤ p) :
    Legal I (omitPage j) (omitPage j) (unitReq f p hp) (if f = j then p else 0) := by
  refine ⟨Finset.subset_insert _ _,by rw [paging_vol,card_omit]; exact le_rfl,?_⟩
  by_cases h : f = j <;> simp [buyCost,rentCost,unitReq,h]

variable (A : Policy (paging k hk))

theorem missing_exists (h : List (Req (Pages k))) : ∃ f, f ∉ A.cache h := by
  have hc : (A.cache h).card ≤ k := by
    cases h with
    | nil => simp [A.empty]
    | cons r rs => rw [← paging_vol hk]; exact (A.legal rs r).2.1
  by_cases hex : ∃ f, f ∉ A.cache h
  · exact hex
  · exfalso
    have hm (f : Pages k) : f ∈ A.cache h :=
      not_not.mp (fun hn => hex ⟨f,hn⟩)
    have he : A.cache h = Finset.univ := by ext f; simp [hm f]
    rw [he,Finset.card_univ,Fintype.card_fin] at hc
    omega

def pick (h : List (Req (Pages k))) (f : Pages k) : Pages k :=
  if f ∈ A.cache h then Classical.choose (missing_exists hk A h) else f

theorem pick_miss (h : List (Req (Pages k))) (f : Pages k) :
    pick hk A h f ∉ A.cache h := by
  unfold pick
  split_ifs with hh
  · exact Classical.choose_spec (missing_exists hk A h)
  · exact hh

def mark (h : List (Req (Pages k))) (f : Pages k) : ℝ :=
  if f ∈ A.cache h then 1 else 0

def bought : List (Req (Pages k)) → ℝ
  | [] => 0
  | r :: h => bought h + mark hk A (r :: h) r.file

theorem bought_nonneg (h : List (Req (Pages k))) : 0 ≤ bought hk A h := by
  induction h with
  | nil => exact le_rfl
  | cons r h ih =>
    rw [bought]; apply add_nonneg ih
    simp only [mark]; split_ifs <;> norm_num

def chase (e : ℝ) (he : 0 ≤ e) : ℕ → List (Req (Pages k)) × Pages k
  | 0 => ([],0)
  | n+1 =>
      let (h, f) := chase e he n
      let g := pick hk A h f
      (unitReq g e he :: h, g)

theorem toll_miss (h : List (Req (Pages k))) (f : Pages k) (hm : f ∉ A.cache h)
    (e : ℝ) (he : 0 ≤ e) :
    e + (1-e)*mark hk A (unitReq f e he :: h) f ≤ A.toll h (unitReq f e he) := by
  have hl := (A.legal h (unitReq f e he)).2.2
  by_cases hn : f ∈ A.cache (unitReq f e he :: h)
  · simp only [buyCost,rentCost,show (unitReq f e he).file = f from rfl, hm, hn,
      not_false_eq_true,and_self,ite_true,add_zero] at hl
    have h₁ : 1 ≤ A.toll h (unitReq f e he) := hl
    simp [mark,hn]
    linarith
  · simp only [buyCost,rentCost,show (unitReq f e he).file = f from rfl, hn,
      false_and,ite_false,zero_add] at hl
    change e ≤ A.toll h (unitReq f e he) at hl
    simpa only [mark,hn,ite_false,mul_zero,add_zero] using hl

/-- Keeping a fixed hole charges exactly one copy of each penalty across
    all the static one-hole comparators. -/
theorem fixed_push {h : List (Req (Pages k))} {v : Pages k → ℝ}
    (hh : ∀ j, History I (omitPage j) h (omitPage j) (v j))
    (g : Pages k) (e : ℝ) (he : 0 ≤ e) :
    ∃ u : Pages k → ℝ,
      (∀ j, History I (omitPage j) (unitReq g e he :: h) (omitPage j) (u j)) ∧
      (∑ j, u j) = (∑ j, v j) + e := by
  let u := fun j => v j + if g = j then e else 0
  refine ⟨u, fun j => .push (hh j) (fixed_legal hk j g e he),?_⟩
  have hd := sum_update u v g (by intro j hj; simp [u, Ne.symm hj])
  simp [u] at hd
  linarith

/-- The dynamic family keeps one copy of each hole other than the request.
    When the request changes from f to g, the comparator missing g loads
    g and switches its hole to f. All the other comparators hit. -/
theorem dynamic_push {h : List (Req (Pages k))} {v : Pages k → ℝ}
    {f : Pages k} (hzero : v f = 0)
    (hh : ∀ j ≠ f, ∃ start, History I (omitPage start) h (omitPage j) (v j))
    (g : Pages k) (e : ℝ) (he : 0 ≤ e) :
    ∃ u : Pages k → ℝ, u g = 0 ∧
      (∀ j ≠ g, ∃ start, History I (omitPage start) (unitReq g e he :: h) (omitPage j) (u j)) ∧
      (∑ j, u j) = (∑ j, v j) + (if g = f then 0 else 1) := by
  by_cases hgf : g = f
  · subst g
    refine ⟨v,hzero,?_,by simp⟩
    intro j hj
    obtain ⟨a,ha⟩ := hh j hj
    have hg : f ≠ j := Ne.symm hj
    have hl := fixed_legal hk j f e he
    rw [ite_eq_right hg] at hl
    exact ⟨a,by simpa using ha.push hl⟩
  let w := fun j => if j = f then v g + 1 else v j
  let u := fun j => if j = g then 0 else w j
  refine ⟨u,by simp [u],?_,?_⟩
  · intro j hj
    by_cases hjf : j = f
    · subst j
      obtain ⟨a,ha⟩ := hh g hgf
      have hl := switch_legal hk hgf e he
      refine ⟨a,?_⟩
      simpa [u,w,Ne.symm hgf] using ha.push hl
    · obtain ⟨a,ha⟩ := hh j hjf
      have hl := fixed_legal hk j g e he
      rw [ite_eq_right (Ne.symm hj)] at hl
      refine ⟨a,?_⟩
      simpa [u,w,hj,hjf] using ha.push hl
  · have d₁ := sum_update w v f (by intro j hj; simp [w,hj])
    have d₂ := sum_update u w g (by intro j hj; simp [u,hj])
    simp [w,hzero] at d₁
    simp [w,u,hgf] at d₂ ⊢
    linarith

structure Trace (e : ℝ) (h : List (Req (Pages k))) (f : Pages k) (n : ℕ) : Prop where
  length_eq : h.length = n
  lower : (n : ℝ)*e + bought hk A h*(1-e) ≤ total I A h
  fixed : ∃ v : Pages k → ℝ, (∀ j, History I (omitPage j) h (omitPage j) (v j)) ∧
    (∑ j, v j) = (n : ℝ)*e
  dynamic : ∃ u : Pages k → ℝ, u f = 0 ∧
    (∀ j ≠ f, ∃ a, History I (omitPage a) h (omitPage j) (u j)) ∧
    (∑ j, u j) + mark hk A h f = bought hk A h

theorem chase_spec (e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    Trace hk A e (chase hk A e he n).1 (chase hk A e he n).2 n := by
  induction n with
  | zero =>
    change Trace hk A e [] 0 0
    refine ⟨rfl,by simp [total,bought],?_,?_⟩
    · exact ⟨fun _ => 0,fun _ => .nil,by simp⟩
    · exact ⟨fun _ => 0,rfl,fun j _ => ⟨j,.nil⟩,by simp [mark,A.empty,bought]⟩
  | succ n ih =>
    let h := (chase hk A e he n).1
    let f := (chase hk A e he n).2
    let g := pick hk A h f
    let H := unitReq g e he :: h
    change Trace hk A e H g (n+1)
    have hi : Trace hk A e h f n := ih
    have ht : (if g = f then (0:ℝ) else 1) = mark hk A h f := by
      by_cases hp : f ∈ A.cache h
      · have hn : g ≠ f := by
          intro E
          have hm : g ∈ A.cache h := by rw [E]; exact hp
          exact pick_miss hk A h f hm
        simp [mark,hp,hn]
      · simp [mark,hp,g,pick]
    have hfee := toll_miss hk A h g (pick_miss hk A h f) e he
    refine ⟨by simp [H,hi.length_eq],?_,?_,?_⟩
    · have h₀ := hi.lower
      have heq : bought hk A H = bought hk A h + mark hk A H g := rfl
      have hf : total I A H = total I A h + A.toll h (unitReq g e he) := rfl
      rw [heq,hf,Nat.cast_succ]
      change e + (1-e)*mark hk A H g ≤ A.toll h (unitReq g e he) at hfee
      nlinarith only [h₀,hfee]
    · obtain ⟨v,hv,heq⟩ := hi.fixed
      obtain ⟨u,hu,hs⟩ := fixed_push hk hv g e he
      refine ⟨u,hu,?_⟩
      rw [hs,heq,Nat.cast_succ]
      ring
    · obtain ⟨v,hvz,hv,heq⟩ := hi.dynamic
      obtain ⟨u,huz,hu,hs⟩ := dynamic_push hk hvz hv g e he
      refine ⟨u,huz,hu,?_⟩
      have he' : bought hk A H = bought hk A h + mark hk A H g := rfl
      rw [hs,ht,add_assoc,he']
      linarith

theorem warm_bound {ρ B : ℝ} (hρ : 0 ≤ ρ) (A : Policy I)
    (hu : ∀ {h T c}, History I ∅ h T c → total I A h ≤ ρ*c+B)
    {h T z} {j : Pages k} (H : History I (omitPage j) h T z) :
    total I A h ≤ ρ*(z+k)+B := by
  obtain ⟨D,c,hc,hb⟩ := cold hk H
  have hh : c ≤ z + k := by
    rw [card_omit] at hb
    linarith [Nat.cast_nonneg (α := ℝ) ((T \ D).card)]
  linarith [hu hc, mul_le_mul_of_nonneg_left hh hρ]

theorem sum_bounds {ρ B e : ℝ} (hρ : 0 ≤ ρ) {n : ℕ} (A : Policy I)
    (hu : ∀ {h T c}, History I ∅ h T c → total I A h ≤ ρ*c+B)
    {h f} (H : Trace hk A e h f n) :
    (2*(k:ℝ)+1)*total I A h ≤ ρ*((n:ℝ)*e + bought hk A h) + (2*(k:ℝ)+1)*(ρ*k+B) := by
  obtain ⟨v,hv,hs⟩ := H.fixed
  obtain ⟨u,huz,hu',hd⟩ := H.dynamic
  have hvb : ∀ j, total I A h ≤ ρ*(v j+k)+B :=
    fun j => warm_bound hk hρ A hu (hv j)
  have hub : ∀ j ∈ omitPage f, total I A h ≤ ρ*(u j+k)+B := by
    intro j hj
    obtain ⟨a,ha⟩ := hu' j (mem_omit.mp hj)
    exact warm_bound hk hρ A hu ha
  have hvsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hvb j)
  have husum := Finset.sum_le_sum (s := omitPage f) hub
  have hfull : (∑ j ∈ omitPage f, u j) = ∑ j : Pages k, u j := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset (Pages k)) u (Finset.mem_univ f)
    rw [← hh, huz, add_zero]; rfl
  have hmark : 0 ≤ mark hk A h f := by unfold mark; split_ifs <;> norm_num
  have hdsum : (∑ j : Pages k,u j) ≤ bought hk A h := by linarith
  have hsum (S : Finset (Pages k)) (w : Pages k→ℝ) :
      (∑ j ∈ S, (ρ*(w j+k)+B)) = ρ * (∑ j ∈ S,w j) + (S.card:ℝ)*(ρ*k+B) := by
    simp_rw [mul_add,add_assoc]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hsum,hs,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_succ] at hvsum
  rw [hsum,card_omit,hfull,Finset.sum_const,nsmul_eq_mul,card_omit] at husum
  have hlim := mul_le_mul_of_nonneg_left hdsum hρ
  nlinarith only [hvsum,husum,hlim]

theorem paging_lower (ρ : ℝ) (H : Competitive I ρ) :
    2*(k:ℝ)+1 ≤ ρ := by
  obtain ⟨hρ,A,B,hB,hA⟩ := H
  by_contra ht
  let R : ℝ := 2*(k:ℝ)+1
  have hlt : ρ < R := lt_of_not_ge ht
  have hp : 0 < R := by linarith
  let e := (R-ρ)/(2*R)
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by linarith)
  have hid : e*(2*R) = R-ρ :=
    (div_mul_cancel₀ _ (show (2*R) ≠ 0 by linarith))
  have hs : ρ ≤ R*(1-e) := by nlinarith only [hid,hlt]
  let d := (R-ρ)*e
  have hd : 0 < d := mul_pos (sub_pos.mpr hlt) he
  obtain ⟨n,hn⟩ := exists_nat_gt (R*(ρ*k+B)/d)
  have hbig : R*(ρ*k+B) < (n:ℝ)*d := (div_lt_iff₀ hd).mp hn
  let h := (chase hk A e he.le n).1
  let f := (chase hk A e he.le n).2
  have htrace : Trace hk A e h f n := chase_spec hk A e he.le n
  have hu := sum_bounds hk hρ A hA htrace
  have hl := mul_le_mul_of_nonneg_left htrace.lower hp.le
  have hc := mul_le_mul_of_nonneg_right hs (bought_nonneg hk A h)
  change R * total I A h ≤ ρ*((n:ℝ)*e+bought hk A h) + R*(ρ*k+B) at hu
  dsimp [d] at hbig
  nlinarith only [hu,hl,hc,hbig]

end Lower

/-- All finite general file systems with the given positive capacity,
    allowing an input-independent additive constant for each policy. -/
def UniversalCompetitive (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ n : ℕ, ∀ P : Model (Fin n), P.capacity = k → Competitive P ρ

theorem exact_deterministic (k : ℕ) (hk : 0 < k) (ρ : ℝ) :
    UniversalCompetitive k ρ ↔ 2*(k:ℝ)+1 ≤ ρ := by
  constructor
  · intro H
    exact Lower.paging_lower hk ρ (H (k+1) (Lower.paging k hk) rfl)
  · intro H n M hM
    apply competitive_exists M
    simpa [factor,hM] using H

end CreditCache
end

