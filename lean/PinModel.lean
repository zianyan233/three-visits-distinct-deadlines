import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push

/-! Three required occurrences, with no condition on the trailing idle time. -/

namespace Pinwheel
open Finset

abbrev NSet := Finset ℕ
abbrev Visit := ℕ × ℕ
abbrev Times := Visit → ℕ

def visits (D : NSet) := D ×ˢ Icc 1 3

@[simp] theorem mem_visits {D : NSet} {d i : ℕ} : (d,i) ∈ visits D ↔ d ∈ D ∧ 1 ≤ i ∧ i ≤ 3 := by
  simp [visits]

theorem visit_count (D : NSet) : (visits D).card = 3 * D.card := by
  simp [visits, Nat.card_Icc, Nat.mul_comm]

def row (d p q r : ℕ) : Prop :=
  0 < p ∧ p < q ∧ q < r ∧ p ≤ d ∧ q ≤ p+d ∧ r ≤ q+d

structure Schedule (D : NSet) (T : Times) : Prop where
  valid : ∀ d ∈ D, row d (T (d,1)) (T (d,2)) (T (d,3))
  slots : (visits D).image T = Ioc 0 (3*D.card)

def Feasible (D : NSet) : Prop := ∃ T, Schedule D T

def Matches (X Y Z : NSet) : Prop :=
  ∃ y z : ℕ → ℕ, X.image y = Y ∧ X.image z = Z ∧ ∀ x ∈ X, x + y x = z x

def total (A : NSet) := ∑ x ∈ A, x

theorem eq_image_inj {A B : NSet} {f : ℕ → ℕ} (e : A.image f = B)
    (c : A.card = B.card) : Set.InjOn f ↑A :=
  card_image_iff.mp (by rw [e, c])

theorem mem_out {A B : NSet} {f : ℕ → ℕ} (e : A.image f = B)
    {x : ℕ} (h : x ∈ A) : f x ∈ B := e ▸ mem_image_of_mem f h

theorem image_exists {A B : NSet} (eq : A.card = B.card) : ∃ f : ℕ → ℕ, A.image f = B := by
  let e := equivOfCardEq eq
  let f := fun i => if h : i ∈ A then (e ⟨i,h⟩).val else 0
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨i,h,rfl⟩ := mem_image.mp ht
    simp [f,h]
  · apply card_le_card
    intro t ht
    obtain ⟨⟨i,h⟩,w⟩ := e.surjective ⟨t,ht⟩
    exact mem_image.mpr ⟨i,h,by simp [f,h,w]⟩

theorem total_image {A : NSet} {f : ℕ → ℕ} (h : Set.InjOn f ↑A) :
    total (A.image f) = ∑ x ∈ A, f x := sum_image h

theorem total_union {A B : NSet} (d : Disjoint A B) :
    total (A ∪ B) = total A + total B := sum_union d

theorem lower_total {A B : NSet} {n : ℕ} (c : A.card = B.card)
    (l : ∀ x ∈ A, x ∉ B → x ≤ n) (r : ∀ x ∈ B, x ∉ A → n < x) :
    total A ≤ total B ∧ (total A = total B → A = B) := by
  by_cases e : A = B
  · rw [e]; exact ⟨le_rfl, fun _ => rfl⟩
  have nempty : (B \ A).Nonempty := by
    by_contra h
    have w : B ⊆ A := by
      intro i hi
      by_contra p
      exact h ⟨i, mem_sdiff.mpr ⟨hi,p⟩⟩
    exact e (eq_of_subset_of_card_le w c.le).symm
  have splitA : total (A \ B) + total (A ∩ B) = total A := by
    simpa [total, sdiff_inter_self_right] using
      (sum_sdiff (f:=fun t : ℕ => t) (inter_subset_left (s₁:=A) (s₂:=B)))
  have splitB : total (B \ A) + total (A ∩ B) = total B := by
    simpa [total, sdiff_inter_self_left] using
      (sum_sdiff (f:=fun t : ℕ => t) (inter_subset_right (s₁:=A) (s₂:=B)))
  have size : (A \ B).card = (B \ A).card := by
    rw [card_sdiff, card_sdiff, inter_comm, c]
  have left : total (A \ B) ≤ ∑ _i ∈ A \ B, n := sum_le_sum fun i h =>
    l i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have right : (∑ _i ∈ B \ A, n) < total (B \ A) := sum_lt_sum_of_nonempty nempty fun i h =>
    r i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  rw [sum_const, size] at left
  rw [sum_const] at right
  omega

theorem Schedule.inj {D : NSet} {T : Times} (s : Schedule D T) : Set.InjOn T ↑(visits D) := by
  apply card_image_iff.mp
  rw [s.slots, visit_count, Nat.card_Ioc, Nat.sub_zero]

def due (v : Visit) := v.1 * v.2

theorem Schedule.due {D : NSet} {T : Times} (s : Schedule D T) {v : Visit}
    (h : v ∈ visits D) : 0 < T v ∧ T v ≤ Pinwheel.due v := by
  obtain ⟨d,k⟩ := v
  obtain ⟨w,a,b⟩ := mem_visits.mp h
  have z := s.valid d w
  unfold row at z
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [Pinwheel.due] <;> omega

def Tight (D : NSet) (n : ℕ) := n ≤ ((visits D).filter (fun v => due v ≤ n)).card

theorem Schedule.after {D : NSet} {T : Times} (s : Schedule D T) {n : ℕ}
    (tight : Tight D n) {v : Visit} (h : v ∈ visits D) (e : n < Pinwheel.due v) : n < T v := by
  let A := (visits D).filter (fun u => Pinwheel.due u ≤ n)
  have w : A.image T ⊆ Ioc 0 n := by
    intro i hi
    obtain ⟨u,m,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_Ioc.mpr ⟨(s.due a).1, (s.due a).2.trans b⟩
  have inc : A ⊆ visits D := filter_subset _ _
  have z : A.image T = Ioc 0 n := eq_of_subset_of_card_le w (by
    rw [card_image_iff.mpr (s.inj.mono (show (A : Set Visit) ⊆ ↑(visits D) from inc)),
        Nat.card_Ioc, Nat.sub_zero]
    exact tight)
  by_contra! t
  have p : T v ∈ A.image T := z.symm ▸ mem_Ioc.mpr ⟨(s.due h).1,t⟩
  obtain ⟨u,m,r⟩ := mem_image.mp p
  have eq := s.inj (inc m) h r
  exact (not_le_of_gt e) (eq ▸ (mem_filter.mp m).2)

end Pinwheel

