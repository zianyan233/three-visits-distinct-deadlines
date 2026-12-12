import PinModel

/-! Deadline sets, including the fresh tasks filling precisely the unused late slots. -/

namespace Pinwheel
open Finset

structure Shape where
  L : ℕ
  pos : 0 < L
  X : NSet
  Y : NSet
  Z : NSet
  cx : X.card = 6*L
  cy : Y.card = 6*L
  cz : Z.card = 6*L
  bx : ∀ d ∈ X, 462*L < d ∧ d ≤ 480*L
  bys : ∀ d ∈ Y, 858*L < d ∧ d ≤ 876*L ∧ d%2 = 0
  bz : ∀ d ∈ Z, 1320*L < d ∧ d ≤ 1356*L ∧ d%2 = 1
  balance : total X + total Y = total Z

theorem sep {A B : NSet} (t : ℕ) (l : ∀ d ∈ A, d ≤ t) (r : ∀ d ∈ B, t < d) :
    Disjoint A B := disjoint_left.mpr fun d ha hb => not_lt_of_ge (l d ha) (r d hb)

namespace Shape
variable (s : Shape)

def low := Ioc (222*s.L) (440*s.L)
def holes := Ioc (430*s.L) (433*s.L) ∪ Ioc (436*s.L) (439*s.L)
def early := Ioc (660*s.L) (858*s.L)
def F := Ioc (858*s.L) (960*s.L) \ s.Y
def odds := (Ioc 0 (18*s.L)).image (fun i => 1320*s.L + 2*i - 1)
def R := s.odds \ s.Z
def J := Ioc (960*s.L) (1320*s.L) ∪ s.R

def delayed := (Ioc (840*s.L) (858*s.L)).image (fun d => 2*d + 240*s.L - 1)
def F2 := s.F.image (fun f => 2*f)
def F3 := s.F.image (fun f => 3*f)
def second (d : ℕ) := if 2*d ∈ s.F3 then 2*d-1 else 2*d
def J2 := s.J.image s.second
def reserved := s.F2 ∪ s.delayed ∪ s.F3 ∪ s.J2
def fresh := Ioc (1716*s.L) (2880*s.L) \ s.reserved
def jobs := s.low ∪ s.X ∪ s.early ∪ s.F ∪ s.J ∪ s.fresh

theorem hole_range {i : ℕ} (h : i ∈ s.holes) : 430*s.L < i ∧ i ≤ 439*s.L := by
  simp only [holes, mem_union, mem_Ioc] at h
  omega

theorem c_holes : s.holes.card = 6*s.L := by
  have w : Disjoint (Ioc (430*s.L) (433*s.L)) (Ioc (436*s.L) (439*s.L)) := by
    simp only [disjoint_left, mem_Ioc]; intro; omega
  rw [holes, card_union_of_disjoint w, Nat.card_Ioc, Nat.card_Ioc]
  omega

theorem memF {d : ℕ} : d ∈ s.F ↔ 858*s.L < d ∧ d ≤ 960*s.L ∧ d ∉ s.Y := by
  simp only [F, mem_sdiff, mem_Ioc, and_assoc]

theorem c_F : s.F.card = 96*s.L := by
  have h : s.Y ⊆ Ioc (858*s.L) (960*s.L) := by
    intro d hd
    obtain ⟨a,b,_⟩ := s.bys d hd
    exact mem_Ioc.mpr ⟨a,by omega⟩
  rw [F, card_sdiff_of_subset h, Nat.card_Ioc, s.cy]
  omega

theorem mem_odds {i : ℕ} :
    i ∈ s.odds ↔ 1320*s.L < i ∧ i ≤ 1356*s.L ∧ i%2 = 1 := by
  simp only [odds, mem_image, mem_Ioc]
  constructor
  · rintro ⟨u,⟨a,b⟩,rfl⟩; omega
  · intro h
    exact ⟨(i-1320*s.L+1)/2, by omega, by omega⟩

theorem memR {i : ℕ} :
    i ∈ s.R ↔ (1320*s.L < i ∧ i ≤ 1356*s.L ∧ i%2 = 1) ∧ i ∉ s.Z := by
  rw [R, mem_sdiff, s.mem_odds]

theorem c_R : s.R.card = 12*s.L := by
  have h : s.Z ⊆ s.odds := fun d hd => s.mem_odds.mpr (s.bz d hd)
  have w : Set.InjOn (fun i => 1320*s.L + 2*i - 1) ↑(Ioc 0 (18*s.L)) := by
    intro i hi j hj e
    simp only [mem_coe, mem_Ioc] at hi hj
    dsimp only at e; omega
  rw [R, card_sdiff_of_subset h, odds, card_image_iff.mpr w, Nat.card_Ioc, s.cz]
  omega

theorem memJ {d : ℕ} : d ∈ s.J ↔ (960*s.L < d ∧ d ≤ 1320*s.L) ∨ d ∈ s.R := by
  rw [J, mem_union, mem_Ioc]

theorem J_range {d : ℕ} (h : d ∈ s.J) : 960*s.L < d ∧ d ≤ 1356*s.L := by
  rw [s.memJ, s.memR] at h; omega

theorem c_J : s.J.card = 372*s.L := by
  have h : Disjoint (Ioc (960*s.L) (1320*s.L)) s.R := by
    simp only [disjoint_left, mem_Ioc, s.memR]; intro; omega
  rw [J, card_union_of_disjoint h, Nat.card_Ioc, s.c_R]
  omega

theorem second_range (d : ℕ) : 2*d-1 ≤ s.second d ∧ s.second d ≤ 2*d := by
  unfold second; split <;> omega

theorem second_inj : Function.Injective s.second := by
  intro a b e
  have := s.second_range a
  have := s.second_range b
  omega

theorem F2_range {t : ℕ} (h : t ∈ s.F2) : 1716*s.L < t ∧ t ≤ 1920*s.L := by
  obtain ⟨d,g,rfl⟩ := mem_image.mp h
  rw [s.memF] at g; omega

theorem F3_range {t : ℕ} (h : t ∈ s.F3) :
    2574*s.L < t ∧ t ≤ 2880*s.L ∧ t%3 = 0 := by
  obtain ⟨d,g,rfl⟩ := mem_image.mp h
  rw [s.memF] at g; omega

theorem delayed_range {t : ℕ} (h : t ∈ s.delayed) :
    1920*s.L < t ∧ t ≤ 1956*s.L ∧ t%2 = 1 := by
  obtain ⟨d,g,rfl⟩ := mem_image.mp h
  rw [mem_Ioc] at g; omega

theorem J2_range {t : ℕ} (h : t ∈ s.J2) :
    1920*s.L < t ∧ t ≤ 2712*s.L := by
  obtain ⟨d,g,rfl⟩ := mem_image.mp h
  have := s.J_range g
  have := s.second_range d
  omega

theorem second_ne (d : ℕ) : s.second d ∉ s.F3 ∧ s.second d ∉ s.delayed := by
  unfold second
  split
  next h =>
    have z := s.F3_range h
    exact ⟨fun e => by have := s.F3_range e; omega, fun e => by have := s.delayed_range e; omega⟩
  next h =>
    exact ⟨h, fun e => by have := s.delayed_range e; omega⟩

theorem reserved_range {t : ℕ} (h : t ∈ s.reserved) : 1716*s.L < t ∧ t ≤ 2880*s.L := by
  simp only [reserved, mem_union] at h
  rcases h with ((h|h)|h)|h
  · have := s.F2_range h; omega
  · have := s.delayed_range h; omega
  · have := s.F3_range h; omega
  · have := s.J2_range h; omega

theorem c_reserved : s.reserved.card = 582*s.L := by
  have a : Disjoint s.F2 s.delayed :=
    sep (1920*s.L) (fun _ h => (s.F2_range h).2) (fun _ h => (s.delayed_range h).1)
  have b : Disjoint (s.F2 ∪ s.delayed) s.F3 := by
    apply sep (1956*s.L)
    · intro d h
      rcases mem_union.mp h with e|e
      · have := s.F2_range e; omega
      · exact (s.delayed_range e).2.1
    · intro d h; have := s.F3_range h; omega
  have c : Disjoint (s.F2 ∪ s.delayed ∪ s.F3) s.J2 := by
    apply disjoint_left.mpr
    intro t h w
    have := s.J2_range w
    obtain ⟨d,_,rfl⟩ := mem_image.mp w
    rcases mem_union.mp h with g|g
    · rcases mem_union.mp g with e|e
      · have := s.F2_range e; omega
      · exact (s.second_ne d).2 e
    · exact (s.second_ne d).1 g
  have w : Set.InjOn (fun d => 2*d + 240*s.L - 1) ↑(Ioc (840*s.L) (858*s.L)) := by
    intro i hi j hj e
    simp only [mem_coe, mem_Ioc] at hi hj
    dsimp only at e; omega
  have z2 : Set.InjOn (fun d : ℕ => 2*d) ↑s.F := by intro a _ b _ h; dsimp only at h; omega
  have z3 : Set.InjOn (fun d : ℕ => 3*d) ↑s.F := by intro a _ b _ h; dsimp only at h; omega
  rw [reserved, card_union_of_disjoint c, card_union_of_disjoint b, card_union_of_disjoint a,
    F2, delayed, F3, J2, card_image_iff.mpr z2, card_image_iff.mpr z3,
    card_image_iff.mpr w, card_image_iff.mpr s.second_inj.injOn,
    s.c_F, s.c_J, Nat.card_Ioc]
  omega

theorem mem_fresh {t : ℕ} :
    t ∈ s.fresh ↔ (1716*s.L < t ∧ t ≤ 2880*s.L) ∧ t ∉ s.reserved := by
  rw [fresh, mem_sdiff, mem_Ioc]

theorem c_fresh : s.fresh.card = 582*s.L := by
  have h : s.reserved ⊆ Ioc (1716*s.L) (2880*s.L) := fun _ w => mem_Ioc.mpr (s.reserved_range w)
  rw [fresh, card_sdiff_of_subset h, Nat.card_Ioc, s.c_reserved]
  omega

theorem mem_jobs {d : ℕ} : d ∈ s.jobs ↔
    d ∈ s.low ∨ d ∈ s.X ∨ d ∈ s.early ∨ d ∈ s.F ∨ d ∈ s.J ∨ d ∈ s.fresh := by
  simp only [jobs, mem_union, or_assoc]

theorem limits {d : ℕ} (h : d ∈ s.jobs) : 222*s.L < d ∧ d ≤ 2880*s.L := by
  rw [s.mem_jobs] at h
  rcases h with h|h|h|h|h|h
  · simp only [low, mem_Ioc] at h; omega
  · have := s.bx d h; omega
  · simp only [early, mem_Ioc] at h; omega
  · rw [s.memF] at h; omega
  · have := s.J_range h; omega
  · rw [s.mem_fresh] at h; omega

theorem c_jobs : s.jobs.card = 1472*s.L := by
  have a : Disjoint s.low s.X := sep (440*s.L)
    (fun _ h => (mem_Ioc.mp h).2) (fun d h => by have := s.bx d h; omega)
  have b : Disjoint (s.low ∪ s.X) s.early := by
    apply sep (660*s.L) _ (fun _ h => (mem_Ioc.mp h).1)
    intro d h
    rcases mem_union.mp h with w|w
    · have := mem_Ioc.mp w; omega
    · have := s.bx d w; omega
  have c : Disjoint (s.low ∪ s.X ∪ s.early) s.F := by
    apply sep (858*s.L) _ (fun _ h => (s.memF.mp h).1)
    intro d h
    simp only [mem_union,low,early,mem_Ioc] at h
    rcases h with (h|h)|h
    · omega
    · have := s.bx d h; omega
    · omega
  have e : Disjoint (s.low ∪ s.X ∪ s.early ∪ s.F) s.J := by
    apply sep (960*s.L) _ (fun _ h => (s.J_range h).1)
    intro d h
    simp only [mem_union,low,early,mem_Ioc,s.memF] at h
    rcases h with ((h|h)|h)|h
    · omega
    · have := s.bx d h; omega
    · omega
    · omega
  have g : Disjoint (s.low ∪ s.X ∪ s.early ∪ s.F ∪ s.J) s.fresh := by
    apply sep (1716*s.L) _ (fun _ h => (s.mem_fresh.mp h).1.1)
    intro d h
    simp only [mem_union,low,early,mem_Ioc,s.memF] at h
    rcases h with (((h|h)|h)|h)|h
    · omega
    · have := s.bx d h; omega
    · omega
    · omega
    · have := s.J_range h; omega
  rw [jobs, card_union_of_disjoint g, card_union_of_disjoint e, card_union_of_disjoint c,
    card_union_of_disjoint b, card_union_of_disjoint a, low, early, Nat.card_Ioc, Nat.card_Ioc,
    s.cx, s.c_F, s.c_J, s.c_fresh]
  omega
end Shape
end Pinwheel

