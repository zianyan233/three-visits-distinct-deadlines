import PinPadding
import PinCut

/-! Uniform distinct-deadline 3-Visits reduction from positive, balanced set NMTS. -/
namespace Pinwheel
open Finset

def reflectNum (k x : ℕ) := k - 2*x
def unreflect (k t : ℕ) := (k - t)/2

theorem undo {k i : ℕ} (h : 2*i ≤ k) : unreflect k (reflectNum k i) = i := by
  unfold unreflect reflectNum
  omega

theorem reflected_inj {k : ℕ} {A : NSet} (h : ∀ i ∈ A, 2*i ≤ k) :
    Set.InjOn (reflectNum k) ↑A := by
  intro i hi j hj e
  rw [← undo (h i hi),← undo (h j hj),e]

theorem reflected_sum {k : ℕ} {A : NSet} (h : ∀ i ∈ A, 2*i ≤ k) :
    total (A.image (reflectNum k)) + (total A + total A) = A.card*k := by
  rw [total_image (reflected_inj h),total,← sum_add_distrib,← sum_add_distrib]
  have z : (∑ i ∈ A, (reflectNum k i + (i+i))) = ∑ _i ∈ A, k := by
    apply sum_congr rfl
    intro i hi
    have := h i hi
    unfold reflectNum
    omega
  have m (n : ℕ) : n • k = n*k := by
    induction n with
    | zero => rw [zero_nsmul,Nat.zero_mul]
    | succ n ih => rw [succ_nsmul,ih,Nat.succ_mul]
  rw [z,sum_const,m]

namespace Source
variable (s : Source)

theorem max_left : ∀ i ∈ s.left, 2*i ≤ 480*s.L+1 := by
  intro i h
  have := s.bounds_left h
  omega
theorem max_right : ∀ i ∈ s.right, 2*i ≤ 876*s.L := by
  intro i h
  have := s.bounds_right h
  omega
theorem max_goal : ∀ i ∈ s.goal, 2*i ≤ 1356*s.L+1 := by
  intro i h
  have := s.bounds_goal h
  omega

def shape : Shape where
  L := s.L
  pos := s.pos
  X := s.left.image (reflectNum (480*s.L+1))
  Y := s.right.image (reflectNum (876*s.L))
  Z := s.goal.image (reflectNum (1356*s.L+1))
  cx := (card_image_iff.mpr (reflected_inj s.max_left)).trans s.cl
  cy := (card_image_iff.mpr (reflected_inj s.max_right)).trans s.cr
  cz := (card_image_iff.mpr (reflected_inj s.max_goal)).trans s.cg
  bx := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_left a
    unfold reflectNum
    omega
  bys := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_right a
    unfold reflectNum
    omega
  bz := by
    intro d h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    have := s.bounds_goal a
    unfold reflectNum
    omega
  balance := by
    have x := reflected_sum s.max_left
    have y := reflected_sum s.max_right
    have z := reflected_sum s.max_goal
    rw [s.cl] at x
    rw [s.cr] at y
    rw [s.cg, show 1356*s.L+1 = 480*s.L+1+876*s.L by omega] at z
    rw [Nat.mul_add (6*s.L) (480*s.L+1)] at z
    rw [show 480*s.L+1+876*s.L = 1356*s.L+1 by omega] at z
    have := s.total_pad
    omega

theorem reflected_iff : Matches s.shape.X s.shape.Y s.shape.Z ↔ Matches s.A s.B s.C := by
  apply Iff.trans _ s.pad_equiv
  apply transport (f:=reflectNum (480*s.L+1)) (g:=reflectNum (876*s.L))
    (h:=reflectNum (1356*s.L+1)) (u:=unreflect (480*s.L+1))
    (v:=unreflect (876*s.L)) (w:=unreflect (1356*s.L+1))
    (fun i e => undo (s.max_left i e))
    (fun i e => undo (s.max_right i e))
    (fun i e => undo (s.max_goal i e))
  intro i hi j hj k hk
  have := s.max_left i hi
  have := s.max_right j hj
  have := s.max_goal k hk
  unfold reflectNum
  omega

/-- A set of positive, pairwise distinct deadlines, without an ordering promise. -/
def deadlines := s.shape.jobs

theorem conjecture62_reduction :
    s.deadlines.card = 1472*s.L ∧
    (∀ d ∈ s.deadlines, 222*s.L < d ∧ d ≤ 2880*s.L ∧ 0 < d ∧ d < 2*s.deadlines.card) ∧
    (Feasible s.deadlines ↔ Matches s.A s.B s.C) := by
  have n : s.deadlines.card = 1472*s.L := s.shape.c_jobs
  refine ⟨n,?_,s.shape.reduction.trans s.reflected_iff⟩
  intro d h
  have p := s.pos
  have e : 222*s.L < d ∧ d ≤ 2880*s.L := s.shape.limits h
  omega

end Source
end Pinwheel

#print axioms Pinwheel.Shape.forward
#print axioms Pinwheel.Shape.tight_cut
#print axioms Pinwheel.Shape.F_rigid
#print axioms Pinwheel.Shape.Q_total
#print axioms Pinwheel.Shape.Last_total
#print axioms Pinwheel.Shape.reverse
#print axioms Pinwheel.Source.pad_equiv
#print axioms Pinwheel.Source.reflected_iff
#print axioms Pinwheel.Source.conjecture62_reduction

