import PinBands

/-! The nominal table is defined even in the absence of a numerical matching. -/

namespace Pinwheel
open Finset

def rank (A : NSet) (d : ℕ) := (A.filter (fun x => x ≤ d)).card

theorem rank_bounds {A : NSet} {d n : ℕ} (h : d ∈ A) (e : ∀ x ∈ A, n < x) :
    0 < rank A d ∧ rank A d ≤ A.card ∧ rank A d ≤ d-n := by
  have w : A.filter (fun x => x ≤ d) ⊆ Ioc n d := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_Ioc.mpr ⟨e x a,b⟩
  refine ⟨card_pos.mpr ⟨d,mem_filter.mpr ⟨h,le_rfl⟩⟩,card_le_card (filter_subset _ _),?_⟩
  rw [← Nat.card_Ioc]
  exact card_le_card w

theorem rank_image (A : NSet) : A.image (rank A) = Ioc 0 A.card := by
  have lt {x y : ℕ} (h : y ∈ A) (e : x < y) : rank A x < rank A y := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨a,b.trans e.le⟩
    · intro s
      exact (not_le_of_gt e) (mem_filter.mp (s (mem_filter.mpr ⟨h,le_rfl⟩))).2
  have inj : Set.InjOn (rank A) ↑A := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((lt hj h).ne eq)
    · exact h
    · exact False.elim ((lt hi h).ne eq.symm)
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_Ioc.mpr ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,
      card_le_card (filter_subset _ _)⟩
  · rw [card_image_iff.mpr inj,Nat.card_Ioc,Nat.sub_zero]

namespace Shape

structure Choice3 (s : Shape) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  r : ℕ → ℕ
  hp : s.X.image p = s.holes
  hq : s.X.image q = s.Y
  hr : s.X.image r = s.Z

variable (s : Shape)

theorem choices : Nonempty (Choice3 s) := by
  obtain ⟨p,hp⟩ := image_exists (s.cx.trans s.c_holes.symm)
  obtain ⟨q,hq⟩ := image_exists (s.cx.trans s.cy.symm)
  obtain ⟨r,hr⟩ := image_exists (s.cx.trans s.cz.symm)
  exact ⟨⟨p,q,r,hp,hq,hr⟩⟩

def assigned (a : Choice3 s) := ∀ x ∈ s.X, x + a.q x = a.r x

theorem matching_choices (w : Matches s.X s.Y s.Z) : ∃ a : Choice3 s, s.assigned a := by
  obtain ⟨q,r,hq,hr,w⟩ := w
  obtain ⟨p,hp⟩ := image_exists (s.cx.trans s.c_holes.symm)
  exact ⟨⟨p,q,r,hp,hq,hr⟩,w⟩

abbrev Triple := ℕ × ℕ × ℕ

def table (a : Choice3 s) (d : ℕ) : Triple :=
  if d ≤ 225*s.L then (d-10*s.L, d+211*s.L, d+432*s.L)
  else if d ≤ 437*s.L then (d-225*s.L, d-7*s.L, d+217*s.L)
  else if d ≤ 440*s.L then (d-222*s.L, d+2*s.L, d+220*s.L)
  else if d ≤ 480*s.L then (a.p d,a.q d,a.r d)
  else if d ≤ 678*s.L then (d, 2*d, d+876*s.L)
  else if d ≤ 840*s.L then (d, d+678*s.L, d+876*s.L)
  else if d ≤ 858*s.L then (d, d+678*s.L, 2*d+240*s.L-1)
  else if d ≤ 960*s.L then (d, 2*d, 3*d)
  else if d ≤ 1356*s.L then (d, s.second d, 2880*s.L + rank s.J d)
  else (d, 3252*s.L + rank s.fresh d, 3834*s.L + rank s.fresh d)

def stamp (a : Choice3 s) (v : Visit) : ℕ :=
  let e := s.table a v.1
  if v.2 = 1 then e.1 else if v.2 = 2 then e.2.1 else e.2.2

def guard (t u : ℕ) : Prop :=
  (t ≤ 1320*s.L → u ≤ 1320*s.L) ∧
  (t ≤ 2574*s.L → u ≤ 2574*s.L) ∧
  (2574*s.L < t → t ≤ 2880*s.L → u ≤ t ∨ (u = t+1 ∧ u%6 = 0))

def good (a : Choice3 s) (d : ℕ) (b : Triple) : Prop :=
  s.guard b.1 d ∧ s.guard b.2.1 (2*d) ∧ s.guard b.2.2 (3*d) ∧
  (s.assigned a → row d b.1 b.2.1 b.2.2)

theorem table_J (a : Choice3 s) {d : ℕ} (h : d ∈ s.J) :
    s.table a d = (d, s.second d, 2880*s.L + rank s.J d) := by
  have := s.J_range h
  unfold table
  split_ifs <;> first | rfl | omega

theorem table_fresh (a : Choice3 s) {d : ℕ} (h : d ∈ s.fresh) :
    s.table a d = (d, 3252*s.L + rank s.fresh d, 3834*s.L + rank s.fresh d) := by
  rw [s.mem_fresh] at h
  unfold table
  split_ifs <;> first | rfl | omega

theorem table_X (a : Choice3 s) {d : ℕ} (h : d ∈ s.X) :
    s.table a d = (a.p d,a.q d,a.r d) := by
  have := s.bx d h
  unfold table
  split_ifs <;> first | rfl | omega

theorem table_F (a : Choice3 s) {d : ℕ} (h : d ∈ s.F) :
    s.table a d = (d,2*d,3*d) := by
  rw [s.memF] at h
  unfold table
  split_ifs <;> first | rfl | omega

theorem good_table (a : Choice3 s) {d : ℕ} (h : d ∈ s.jobs) : s.good a d (s.table a d) := by
  have pos := s.pos
  rw [s.mem_jobs] at h
  rcases h with h|h|h|h|h|h
  · simp only [low, mem_Ioc] at h
    unfold table
    split_ifs <;> first | omega | (simp only [good, guard, row]; omega)
  · rw [s.table_X a h]
    have x := s.bx d h
    have p := s.hole_range (mem_out a.hp h)
    have q := s.bys _ (mem_out a.hq h)
    have r := s.bz _ (mem_out a.hr h)
    simp only [good, guard, row]
    exact ⟨by omega, by omega, by omega, fun eq => by have := eq d h; omega⟩
  · simp only [early, mem_Ioc] at h
    unfold table
    split_ifs <;> first | omega | (simp only [good, guard, row]; omega)
  · rw [s.table_F a h]
    rw [s.memF] at h
    simp only [good, guard, row]
    omega
  · rw [s.table_J a h]
    have j := s.J_range h
    have b := rank_bounds h (fun _ m => (s.J_range m).1)
    rw [s.c_J] at b
    simp only [good, guard, row]
    unfold second
    split
    next u => have := s.F3_range u; omega
    next => omega
  · rw [s.table_fresh a h]
    have b := rank_bounds h (fun _ m => (s.mem_fresh.mp m).1.1)
    rw [s.c_fresh] at b
    rw [s.mem_fresh] at h
    simp only [good, guard, row]
    omega

theorem stamp_guard (a : Choice3 s) {v : Visit} (h : v ∈ visits s.jobs) :
    s.guard (s.stamp a v) (due v) := by
  obtain ⟨d,k⟩ := v
  obtain ⟨e,l,u⟩ := mem_visits.mp h
  obtain ⟨p,q,r,_⟩ := s.good_table a e
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl
  · simpa [stamp,due] using p
  · simpa [stamp,due,Nat.mul_comm] using q
  · simpa [stamp,due,Nat.mul_comm] using r

theorem stamp_rows {a : Choice3 s} (e : s.assigned a) {d : ℕ} (h : d ∈ s.jobs) :
    row d (s.stamp a (d,1)) (s.stamp a (d,2)) (s.stamp a (d,3)) := by
  simpa [stamp] using (s.good_table a h).2.2.2 e

end Shape
end Pinwheel

