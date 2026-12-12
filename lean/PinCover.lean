import PinCalendar

/-! Covering all slots with the nominal timetable. -/
namespace Pinwheel.Shape
open Finset

variable (s : Shape) (a : Choice3 s)
def occupied := (visits s.jobs).image (s.stamp a)

def contains (b : Triple) : Prop :=
  b.1 ∈ s.occupied a ∧ b.2.1 ∈ s.occupied a ∧ b.2.2 ∈ s.occupied a

theorem all_three {d : ℕ} (h : d ∈ s.jobs) : s.contains a (s.table a d) := by
  refine ⟨mem_image.mpr ⟨(d,1),mem_visits.mpr ⟨h,by decide⟩,rfl⟩,
    mem_image.mpr ⟨(d,2),mem_visits.mpr ⟨h,by decide⟩,rfl⟩,
    mem_image.mpr ⟨(d,3),mem_visits.mpr ⟨h,by decide⟩,rfl⟩⟩

theorem at_low₁ {d : ℕ} (h : 222*s.L < d ∧ d ≤ 225*s.L) :
    s.contains a (d-10*s.L, d+211*s.L, d+432*s.L) := by
  have z : d ∈ s.low := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inl z))
  have e : s.table a d = (d-10*s.L, d+211*s.L, d+432*s.L) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_low₂ {d : ℕ} (h : 225*s.L < d ∧ d ≤ 437*s.L) :
    s.contains a (d-225*s.L, d-7*s.L, d+217*s.L) := by
  have z : d ∈ s.low := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inl z))
  have e : s.table a d = (d-225*s.L, d-7*s.L, d+217*s.L) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_low₃ {d : ℕ} (h : 437*s.L < d ∧ d ≤ 440*s.L) :
    s.contains a (d-222*s.L, d+2*s.L, d+220*s.L) := by
  have z : d ∈ s.low := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inl z))
  have e : s.table a d = (d-222*s.L, d+2*s.L, d+220*s.L) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_early₁ {d : ℕ} (h : 660*s.L < d ∧ d ≤ 678*s.L) :
    s.contains a (d, 2*d, d+876*s.L) := by
  have z : d ∈ s.early := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inl z))
  have e : s.table a d = (d, 2*d, d+876*s.L) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_early₂ {d : ℕ} (h : 678*s.L < d ∧ d ≤ 840*s.L) :
    s.contains a (d, d+678*s.L, d+876*s.L) := by
  have z : d ∈ s.early := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inl z))
  have e : s.table a d = (d, d+678*s.L, d+876*s.L) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_early₃ {d : ℕ} (h : 840*s.L < d ∧ d ≤ 858*s.L) :
    s.contains a (d, d+678*s.L, 2*d+240*s.L-1) := by
  have z : d ∈ s.early := mem_Ioc.mpr (by omega)
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inl z))
  have e : s.table a d = (d, d+678*s.L, 2*d+240*s.L-1) := by
    unfold table
    split_ifs <;> first | rfl | omega
  rw [e] at w
  exact w

theorem at_X {d : ℕ} (h : d ∈ s.X) : s.contains a (a.p d,a.q d,a.r d) := by
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inl h))
  rw [s.table_X a h] at w
  exact w

theorem at_F {d : ℕ} (h : d ∈ s.F) : s.contains a (d,2*d,3*d) := by
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inl h))
  rw [s.table_F a h] at w
  exact w

theorem at_J {d : ℕ} (h : d ∈ s.J) : s.contains a (d,s.second d,2880*s.L+rank s.J d) := by
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h))
  rw [s.table_J a h] at w
  exact w

theorem at_fresh {d : ℕ} (h : d ∈ s.fresh) : s.contains a (d,3252*s.L+rank s.fresh d,3834*s.L+rank s.fresh d) := by
  have w := s.all_three a (d:=d) (s.mem_jobs.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| h))
  rw [s.table_fresh a h] at w
  exact w

theorem cover_holes {t : ℕ} (h : t ∈ s.holes) : t ∈ s.occupied a := by
  rw [← a.hp] at h
  obtain ⟨d,z,rfl⟩ := mem_image.mp h
  exact (s.at_X a z).1

theorem cover_low {t : ℕ} (h : 0 < t ∧ t ≤ 660*s.L) : t ∈ s.occupied a := by
  by_cases h212 : t ≤ 212*s.L
  · have w := (s.at_low₂ a (d:=(t+225*s.L)) (by omega)).1
    change (t+225*s.L)-225*s.L ∈ s.occupied a at w
    rwa [show (t+225*s.L)-225*s.L = t by omega] at w
  by_cases h215 : t ≤ 215*s.L
  · have w := (s.at_low₁ a (d:=(t+10*s.L)) (by omega)).1
    change (t+10*s.L)-10*s.L ∈ s.occupied a at w
    rwa [show (t+10*s.L)-10*s.L = t by omega] at w
  by_cases h218 : t ≤ 218*s.L
  · have w := (s.at_low₃ a (d:=(t+222*s.L)) (by omega)).1
    change (t+222*s.L)-222*s.L ∈ s.occupied a at w
    rwa [show (t+222*s.L)-222*s.L = t by omega] at w
  by_cases h430 : t ≤ 430*s.L
  · have w := (s.at_low₂ a (d:=(t+7*s.L)) (by omega)).2.1
    change (t+7*s.L)-7*s.L ∈ s.occupied a at w
    rwa [show (t+7*s.L)-7*s.L = t by omega] at w
  by_cases h433 : t ≤ 433*s.L
  · exact s.cover_holes a (by simp only [holes,mem_union,mem_Ioc]; omega)
  by_cases h436 : t ≤ 436*s.L
  · have w := (s.at_low₁ a (d:=(t-211*s.L)) (by omega)).2.1
    change (t-211*s.L)+211*s.L ∈ s.occupied a at w
    rwa [show (t-211*s.L)+211*s.L = t by omega] at w
  by_cases h439 : t ≤ 439*s.L
  · exact s.cover_holes a (by simp only [holes,mem_union,mem_Ioc]; omega)
  by_cases h442 : t ≤ 442*s.L
  · have w := (s.at_low₃ a (d:=(t-2*s.L)) (by omega)).2.1
    change (t-2*s.L)+2*s.L ∈ s.occupied a at w
    rwa [show (t-2*s.L)+2*s.L = t by omega] at w
  by_cases h654 : t ≤ 654*s.L
  · have w := (s.at_low₂ a (d:=(t-217*s.L)) (by omega)).2.2
    change (t-217*s.L)+217*s.L ∈ s.occupied a at w
    rwa [show (t-217*s.L)+217*s.L = t by omega] at w
  by_cases h657 : t ≤ 657*s.L
  · have w := (s.at_low₁ a (d:=(t-432*s.L)) (by omega)).2.2
    change (t-432*s.L)+432*s.L ∈ s.occupied a at w
    rwa [show (t-432*s.L)+432*s.L = t by omega] at w
  have w := (s.at_low₃ a (d:=(t-220*s.L)) (by omega)).2.2
  change (t-220*s.L)+220*s.L ∈ s.occupied a at w
  rwa [show (t-220*s.L)+220*s.L = t by omega] at w

theorem cover_middle {t : ℕ} (h : 660*s.L < t ∧ t ≤ 1320*s.L) :
    t ∈ s.occupied a := by
  by_cases h1 : t ≤ 678*s.L
  · exact (s.at_early₁ a (d:=t) (by omega)).1
  by_cases h2 : t ≤ 840*s.L
  · exact (s.at_early₂ a (d:=t) (by omega)).1
  by_cases h3 : t ≤ 858*s.L
  · exact (s.at_early₃ a (d:=t) (by omega)).1
  by_cases h4 : t ≤ 960*s.L
  · by_cases y : t ∈ s.Y
    · rw [← a.hq] at y
      obtain ⟨d,z,rfl⟩ := mem_image.mp y
      exact (s.at_X a z).2.1
    · exact (s.at_F a (d:=t) (s.memF.mpr ⟨by omega,h4,y⟩)).1
  exact (s.at_J a (d:=t) (s.memJ.mpr (Or.inl (by omega)))).1

theorem cover_high {t : ℕ} (h : 1320*s.L < t ∧ t ≤ 1716*s.L) :
    t ∈ s.occupied a := by
  by_cases h1 : t ≤ 1356*s.L
  · by_cases even : t%2 = 0
    · have w := (s.at_early₁ a (d:=t/2) (by omega)).2.1
      change 2*(t/2) ∈ s.occupied a at w
      rwa [show 2*(t/2)=t by omega] at w
    · by_cases z : t ∈ s.Z
      · rw [← a.hr] at z
        obtain ⟨d,w,rfl⟩ := mem_image.mp z
        exact (s.at_X a w).2.2
      · exact (s.at_J a (d:=t) (s.memJ.mpr (Or.inr (s.memR.mpr ⟨by omega,z⟩)))).1
  by_cases h2 : t ≤ 1518*s.L
  · have w := (s.at_early₂ a (d:=t-678*s.L) (by omega)).2.1
    change t-678*s.L+678*s.L ∈ s.occupied a at w
    rwa [show t-678*s.L+678*s.L=t by omega] at w
  by_cases h3 : t ≤ 1536*s.L
  · have w := (s.at_early₃ a (d:=t-678*s.L) (by omega)).2.1
    change t-678*s.L+678*s.L ∈ s.occupied a at w
    rwa [show t-678*s.L+678*s.L=t by omega] at w
  by_cases h4 : t ≤ 1554*s.L
  · have w := (s.at_early₁ a (d:=t-876*s.L) (by omega)).2.2
    change t-876*s.L+876*s.L ∈ s.occupied a at w
    rwa [show t-876*s.L+876*s.L=t by omega] at w
  have w := (s.at_early₂ a (d:=t-876*s.L) (by omega)).2.2
  change t-876*s.L+876*s.L ∈ s.occupied a at w
  rwa [show t-876*s.L+876*s.L=t by omega] at w

theorem cover_reserved {t : ℕ} (h : 1716*s.L < t ∧ t ≤ 2880*s.L) :
    t ∈ s.occupied a := by
  by_cases z : t ∈ s.reserved
  · simp only [reserved,mem_union] at z
    rcases z with ((z|z)|z)|z
    · obtain ⟨d,g,rfl⟩ := mem_image.mp z
      exact (s.at_F a g).2.1
    · obtain ⟨d,g,rfl⟩ := mem_image.mp z
      exact (s.at_early₃ a (mem_Ioc.mp g)).2.2
    · obtain ⟨d,g,rfl⟩ := mem_image.mp z
      exact (s.at_F a g).2.2
    · obtain ⟨d,g,rfl⟩ := mem_image.mp z
      exact (s.at_J a g).2.1
  exact (s.at_fresh a (d:=t) (s.mem_fresh.mpr ⟨h,z⟩)).1

theorem cover_tail {t : ℕ} (h : 2880*s.L < t ∧ t ≤ 4416*s.L) :
    t ∈ s.occupied a := by
  by_cases h1 : t ≤ 3252*s.L
  · have g : t-2880*s.L ∈ s.J.image (rank s.J) := by
      rw [rank_image,s.c_J,mem_Ioc]; omega
    obtain ⟨d,z,e⟩ := mem_image.mp g
    have w := (s.at_J a z).2.2
    change 2880*s.L + rank s.J d ∈ s.occupied a at w
    rwa [show 2880*s.L + rank s.J d = t by omega] at w
  by_cases h2 : t ≤ 3834*s.L
  · have g : t-3252*s.L ∈ s.fresh.image (rank s.fresh) := by
      rw [rank_image,s.c_fresh,mem_Ioc]; omega
    obtain ⟨d,z,e⟩ := mem_image.mp g
    have w := (s.at_fresh a z).2.1
    change 3252*s.L + rank s.fresh d ∈ s.occupied a at w
    rwa [show 3252*s.L + rank s.fresh d = t by omega] at w
  have g : t-3834*s.L ∈ s.fresh.image (rank s.fresh) := by
    rw [rank_image,s.c_fresh,mem_Ioc]; omega
  obtain ⟨d,z,e⟩ := mem_image.mp g
  have w := (s.at_fresh a z).2.2
  change 3834*s.L + rank s.fresh d ∈ s.occupied a at w
  rwa [show 3834*s.L + rank s.fresh d = t by omega] at w

theorem calendar : s.occupied a = Ioc 0 (3*s.jobs.card) := by
  symm
  apply eq_of_subset_of_card_le
  · intro t h
    rw [s.c_jobs,mem_Ioc] at h
    by_cases h1 : t ≤ 660*s.L
    · exact s.cover_low a (by omega)
    by_cases h2 : t ≤ 1320*s.L
    · exact s.cover_middle a (by omega)
    by_cases h3 : t ≤ 1716*s.L
    · exact s.cover_high a (by omega)
    by_cases h4 : t ≤ 2880*s.L
    · exact s.cover_reserved a (by omega)
    exact s.cover_tail a (by omega)
  · rw [Nat.card_Ioc,Nat.sub_zero,← visit_count]
    exact card_image_le

theorem forward (w : Matches s.X s.Y s.Z) : Feasible s.jobs := by
  obtain ⟨b,h⟩ := s.matching_choices w
  exact ⟨s.stamp b,fun d e => s.stamp_rows h e,s.calendar b⟩

end Pinwheel.Shape
