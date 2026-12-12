import PinCover

/-! Tight cuts force the middle blockers, even for completely different schedules. -/
namespace Pinwheel.Shape
open Finset

variable (s : Shape)

theorem tight_cut {n : ℕ} (e : n = 1320*s.L ∨
    (2574*s.L ≤ n ∧ n ≤ 2880*s.L ∧ (n+1)%6 ≠ 0)) : Tight s.jobs n := by
  obtain ⟨a⟩ := s.choices
  let V := (visits s.jobs).filter (fun v => due v ≤ n)
  have cover : Ioc 0 n ⊆ V.image (s.stamp a) := by
    intro t h
    rw [mem_Ioc] at h
    have w : t ∈ s.occupied a := by rw [s.calendar, mem_Ioc, s.c_jobs]; omega
    obtain ⟨v,m,rfl⟩ := mem_image.mp w
    have b := s.stamp_guard a m
    unfold guard at b
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨m,by omega⟩,rfl⟩
  have z := (card_le_card cover).trans card_image_le
  rw [Nat.card_Ioc,Nat.sub_zero] at z
  exact z

theorem X_job {x : ℕ} (h : x ∈ s.X) : x ∈ s.jobs :=
  s.mem_jobs.mpr (Or.inr (Or.inl h))
theorem F_job {f : ℕ} (h : f ∈ s.F) : f ∈ s.jobs :=
  s.mem_jobs.mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))

variable {T : Times}

theorem F_rigid_odd (w : Schedule s.jobs T) {f : ℕ} (h : f ∈ s.F) (odd : f%2 = 1) :
    T (f,1) = f := by
  have hd := s.F_job h
  have v := w.valid f hd
  unfold row at v
  rw [s.memF] at h
  have b := s.tight_cut (n:=3*f-1) (Or.inr (by omega))
  have r := w.after b (v:=(f,3)) (mem_visits.mpr ⟨hd,by decide⟩)
    (by simp only [due]; omega)
  omega

theorem F_rigid (w : Schedule s.jobs T) {f : ℕ} (h : f ∈ s.F) : T (f,1) = f := by
  by_cases odd : f%2 = 1
  · exact s.F_rigid_odd w h odd
  have hd := s.F_job h
  have v := w.valid f hd
  unfold row at v
  have g := s.memF.mp h
  have b := s.tight_cut (n:=3*f-2) (Or.inr (by omega))
  have r := w.after b (v:=(f,3)) (mem_visits.mpr ⟨hd,by decide⟩)
    (by simp only [due]; omega)
  have a : f-1 ∈ s.F := by
    apply s.memF.mpr
    refine ⟨by omega,by omega,fun e => ?_⟩
    have := s.bys _ e
    omega
  have z := s.F_rigid_odd w a (by omega)
  by_contra neq
  have k := w.inj ((mem_visits (d:=f) (i:=1)).mpr ⟨hd,by decide⟩)
    ((mem_visits (d:=f-1) (i:=1)).mpr ⟨s.F_job a,by decide⟩) (by omega)
  have := congrArg Prod.fst k
  change f = f-1 at this
  omega

def Q (T : Times) := s.X.image (fun x => T (x,2))
def Last (T : Times) := s.X.image (fun x => T (x,3))

theorem xinj (w : Schedule s.jobs T) {i : ℕ} (g : 1 ≤ i ∧ i ≤ 3) :
    Set.InjOn (fun x => T (x,i)) ↑s.X := by
  intro x hx y hy eq
  exact congrArg Prod.fst (w.inj (mem_visits.mpr ⟨s.X_job hx,g⟩)
    (mem_visits.mpr ⟨s.X_job hy,g⟩) eq)

theorem Q_total (w : Schedule s.jobs T) :
    total (s.Q T) ≤ total s.Y ∧ (total (s.Q T) = total s.Y → s.Q T = s.Y) := by
  apply lower_total (n:=858*s.L)
  · rw [Q,card_image_iff.mpr (s.xinj w (by decide)),s.cx,s.cy]
  · intro t ht hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have b := s.bx x hx
    have v := w.valid x (s.X_job hx)
    unfold row at v
    by_contra! e
    have f : T (x,2) ∈ s.F := s.memF.mpr ⟨e, by omega, hy⟩
    have z := w.inj ((mem_visits (i:=1)).mpr ⟨s.F_job f,by decide⟩)
      ((mem_visits (i:=2)).mpr ⟨s.X_job hx,by decide⟩) (s.F_rigid w f)
    exact (by decide : (1:ℕ) ≠ 2) (congrArg Prod.snd z)
  · exact fun t h _ => (s.bys t h).1

theorem last_after (w : Schedule s.jobs T) {x : ℕ} (h : x ∈ s.X) :
    1320*s.L < T (x,3) := by
  have b := s.bx x h
  exact w.after (s.tight_cut (Or.inl rfl))
    (mem_visits.mpr ⟨s.X_job h,by decide⟩) (by simp only [due]; omega)

def zone := Ioc (1320*s.L) (1356*s.L)
def rest := s.zone \ s.Z
def barrier (i : ℕ) : Visit := if i%2 = 0 then (i/2,2) else (i,1)
def lifted (T : Times) := s.rest.image (fun i => T (barrier i))

theorem zone_Z : s.Z ⊆ s.zone :=
  fun i h => mem_Ioc.mpr ⟨(s.bz i h).1,(s.bz i h).2.1⟩

theorem barrier_info {i : ℕ} (h : i ∈ s.rest) :
    barrier i ∈ visits s.jobs ∧ due (barrier i) = i ∧ (barrier i).2 < 3 := by
  obtain ⟨m,z⟩ := mem_sdiff.mp h
  rw [zone,mem_Ioc] at m
  unfold barrier
  split
  next e =>
    have w : i/2 ∈ s.early := mem_Ioc.mpr (by omega)
    have g : i/2 ∈ s.jobs := s.mem_jobs.mpr (Or.inr (Or.inr (Or.inl w)))
    exact ⟨mem_visits.mpr ⟨g,by decide⟩,by simp only [due]; omega,by simp⟩
  next e =>
    have j : i ∈ s.J := s.memJ.mpr (Or.inr (s.memR.mpr ⟨by omega,z⟩))
    have g : i ∈ s.jobs := s.mem_jobs.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl j)))))
    exact ⟨mem_visits.mpr ⟨g,by decide⟩,by simp [due],by simp⟩

theorem barrier_time (w : Schedule s.jobs T) {i : ℕ} (h : i ∈ s.rest) :
    1320*s.L < T (barrier i) ∧ T (barrier i) ≤ i := by
  obtain ⟨m,e,_⟩ := s.barrier_info h
  have r := (mem_Ioc.mp (mem_sdiff.mp h).1).1
  exact ⟨w.after (s.tight_cut (Or.inl rfl)) m (e.symm ▸ r), (w.due m).2.trans_eq e⟩

theorem lifted_inj (w : Schedule s.jobs T) : Set.InjOn (fun i => T (barrier i)) ↑s.rest := by
  intro i hi j hj eq
  obtain ⟨u,e,_⟩ := s.barrier_info hi
  obtain ⟨v,f,_⟩ := s.barrier_info hj
  exact e.symm.trans ((congrArg due (w.inj u v eq)).trans f)

theorem lifted_total (w : Schedule s.jobs T) :
    total (s.lifted T) ≤ total s.rest ∧ (total (s.lifted T) = total s.rest → s.lifted T = s.rest) := by
  have le : ∀ i ∈ s.rest, T (barrier i) ≤ i := fun _ h => (s.barrier_time w h).2
  have eq : total (s.lifted T) = ∑ i ∈ s.rest, T (barrier i) := total_image (s.lifted_inj w)
  rw [eq]
  refine ⟨sum_le_sum le,fun e => ?_⟩
  have all := (sum_eq_sum_iff_of_le le).mp e
  exact eq_of_subset_of_card_le (by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (all j hj).symm ▸ hj) (by rw [lifted, card_image_iff.mpr (s.lifted_inj w)])

theorem lifted_disjoint (w : Schedule s.jobs T) : Disjoint (s.lifted T) (s.Last T) := by
  apply disjoint_left.mpr
  intro i h b
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,e⟩ := mem_image.mp b
  obtain ⟨d,_,z⟩ := s.barrier_info hj
  have l : (barrier j).2 = 3 := congrArg Prod.snd
    (w.inj d ((mem_visits (i:=3)).mpr ⟨s.X_job hx,by decide⟩) e.symm)
  omega



theorem zone_bound (w : Schedule s.jobs T) :
    total s.zone ≤ total (s.lifted T ∪ s.Last T) ∧
    (total s.zone = total (s.lifted T ∪ s.Last T) → s.zone = s.lifted T ∪ s.Last T) := by
  apply lower_total (n:=1356*s.L)
  · rw [card_union_of_disjoint (s.lifted_disjoint w), lifted, Last,
        card_image_iff.mpr (s.lifted_inj w), card_image_iff.mpr (s.xinj w (by decide)),
        rest, card_sdiff_of_subset s.zone_Z, s.cz, s.cx, zone, Nat.card_Ioc]
    omega
  · exact fun _ h _ => (mem_Ioc.mp h).2
  · intro i e h
    apply lt_of_not_ge
    intro z
    apply h
    apply mem_Ioc.mpr
    refine ⟨?_,z⟩
    rcases mem_union.mp e with k|k
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp k
      exact (s.barrier_time w hj).1
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp k
      exact s.last_after w hj

theorem Last_total (w : Schedule s.jobs T) :
    total s.Z ≤ total (s.Last T) ∧ (total s.Z = total (s.Last T) → s.Last T = s.Z) := by
  obtain ⟨lb,e⟩ := s.zone_bound w
  obtain ⟨ub,h⟩ := s.lifted_total w
  have z : total s.rest + total s.Z = total s.zone :=
    sum_sdiff (f:=fun i => i) s.zone_Z
  have u := total_union (s.lifted_disjoint w)
  refine ⟨by omega, fun q => ?_⟩
  have b := e (by omega)
  have c := h (by omega)
  have d := s.lifted_disjoint w
  rw [c,rest] at d b
  apply eq_of_subset_of_card_le
  · intro i hi
    have m : i ∈ s.zone := by rw [b]; exact mem_union_right _ hi
    by_contra no
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨m,no⟩) hi
  · rw [Last,card_image_iff.mpr (s.xinj w (by decide)),s.cz,s.cx]

theorem reverse (w : Schedule s.jobs T) : Matches s.X s.Y s.Z := by
  obtain ⟨qle,qe⟩ := s.Q_total w
  obtain ⟨rle,re⟩ := s.Last_total w
  have bal := s.balance
  have iq : total (s.Q T) = ∑ i ∈ s.X, T (i,2) := total_image (s.xinj w (by decide))
  have ir : total (s.Last T) = ∑ i ∈ s.X, T (i,3) := total_image (s.xinj w (by decide))
  have point : ∀ i ∈ s.X, T (i,3) ≤ i + T (i,2) := by
    intro i h
    have := w.valid i (s.X_job h)
    unfold row at this
    omega
  have chain := sum_le_sum point
  rw [sum_add_distrib, ← iq, ← ir] at chain
  change total (s.Last T) ≤ total s.X + total (s.Q T) at chain
  refine ⟨fun i => T (i,2), fun i => T (i,3), qe (by omega), re (by omega), ?_⟩
  have eq : (∑ i ∈ s.X, T (i,3)) = ∑ i ∈ s.X, (i + T (i,2)) := by
    rw [sum_add_distrib,← ir,← iq]
    change total (s.Last T) = total s.X + total (s.Q T)
    omega
  exact fun i h => ((sum_eq_sum_iff_of_le point).mp eq i h).symm

theorem reduction : Feasible s.jobs ↔ Matches s.X s.Y s.Z :=
  ⟨fun ⟨_,h⟩ => s.reverse h, s.forward⟩

end Pinwheel.Shape

#print axioms Pinwheel.Shape.reduction

