import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.RootNarrowing
/-!
Restricting the common real start gives an actual angular narrowing. All
contours, determinations, selected joins and quantitative controls are
retained on the restricted rooms, as required in §3, lines 91–112 and 321–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Retain a room's angular data and move its real start forwards. -/
def tailBandRoom {sign : Bool} (B : BandRoom sign) (start : ℝ)
    (hstart : B.start ≤ start) : BandRoom sign :=
  { B with
    start := start
    smooth_good := B.smooth_good.mono (Set.Ioi_subset_Ioi hstart)
    collar_positive := fun u hu => B.collar_positive u (hstart.trans_lt hu)
    side_positive := fun u hu => B.side_positive u (hstart.trans_lt hu)
    collar_small := fun u hu => B.collar_small u (hstart.trans_lt hu)
    ordered := fun u hu => B.ordered u (hstart.trans_lt hu) }

/-- Every angular estimate restricts to the later common start, while
all angular functions and numerical parameters stay fixed. -/
noncomputable def tailAngularGeometry (geometry : AngularGeometry P)
    (start : ℝ) (hstart : geometry.commonStart ≤ start) : AngularGeometry P := by
  have hroom (sign : Bool) (j : Fin m) : (geometry.room sign j).start ≤ start := by
    rwa [geometry.common_start]
  let room : (sign : Bool) → Fin m → BandRoom sign :=
    fun sign j => tailBandRoom (geometry.room sign j) start (hroom sign j)
  have horiginal (sign : Bool) (j : Fin m) (u : ℝ) (hu : (room sign j).start < u) :
      (geometry.room sign j).start < u := (hroom sign j).trans_lt hu
  have hdomain (sign : Bool) (j : Fin m) :
      (room sign j).domain ⊆ (geometry.room sign j).domain :=
    fun z hz => ⟨horiginal sign j z.re hz.1, hz.2⟩
  have hcollar (sign : Bool) (j : Fin m) :
      (room sign j).collar ⊆ (geometry.room sign j).collar :=
    fun z hz => ⟨hdomain sign j hz.1, hz.2⟩
  have hfringe (sign : Bool) (j : Fin m) :
      (room sign j).fringe ⊆ (geometry.room sign j).fringe :=
    fun z hz => ⟨hdomain sign j hz.1, hz.2⟩
  exact { geometry with
    room := room
    commonStart := start
    common_start := fun _ _ => rfl
    path_start := geometry.path_start.trans hstart
    domain_inside := fun sign j z hz => geometry.domain_inside sign j (hdomain sign j hz)
    path_domain := fun sign j z hz => geometry.path_domain sign j (hdomain sign j hz)
    reference_positive := fun sign j i u hu =>
      geometry.reference_positive sign j i u (horiginal sign j u hu)
    real_rate_bounds := fun sign j i u hu =>
      geometry.real_rate_bounds sign j i u (horiginal sign j u hu)
    real_rate_order := fun sign j i l u hu hil =>
      geometry.real_rate_order sign j i l u (horiginal sign j u hu) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      geometry.real_gap_bounds sign j i l u (horiginal sign j u hu) hil
    relative_gap_speed := fun sign j i hi u hu =>
      geometry.relative_gap_speed sign j i hi u (horiginal sign j u hu)
    reference_jet_bounds := fun sign j i r u hr horder hu =>
      geometry.reference_jet_bounds sign j i r u hr horder (horiginal sign j u hu)
    gap_jet_bounds := fun sign j i l r u hil hr horder hu =>
      geometry.gap_jet_bounds sign j i l r u hil hr horder (horiginal sign j u hu)
    second_rate_small := fun sign j i u hu =>
      geometry.second_rate_small sign j i u (horiginal sign j u hu)
    angular_width := fun sign j z hz => geometry.angular_width sign j z (hdomain sign j hz)
    angular_real := fun sign j i z hji hz =>
      geometry.angular_real sign j i z hji (hdomain sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      geometry.angular_imaginary sign j i z hji (hdomain sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      geometry.angular_gap sign j i l z hji hil (hdomain sign j hz)
    angular_speed := fun sign j i z hji hz =>
      geometry.angular_speed sign j i z hji (hdomain sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      geometry.vertical_real_speed sign j i z hji (hdomain sign j hz)
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdomain sign j hz) hU
    free_path_jets := fun sign j l r z hji hr hz =>
      geometry.free_path_jets sign j l r z hji hr (hdomain sign j hz)
    collar_width_lower := fun sign j u hu =>
      geometry.collar_width_lower sign j u (horiginal sign j u hu)
    collar_width_upper := fun sign j u hu =>
      geometry.collar_width_upper sign j u (horiginal sign j u hu)
    collar_width_quarter := fun sign j u hu =>
      geometry.collar_width_quarter sign j u (horiginal sign j u hu)
    side_width_lower := fun sign j u hu =>
      geometry.side_width_lower sign j u (horiginal sign j u hu)
    rates_positive := fun sign j u hu => geometry.rates_positive sign j u (horiginal sign j u hu)
    good_equation := fun sign j u hu => geometry.good_equation sign j u (horiginal sign j u hu)
    good_phase := fun sign j u hu => geometry.good_phase sign j u (horiginal sign j u hu)
    side_equation := fun sign j u hu => geometry.side_equation sign j u (horiginal sign j u hu)
    side_approximation := fun sign j z hz =>
      geometry.side_approximation sign j z (hdomain sign j hz)
    good_cost := fun sign j z hz => geometry.good_cost sign j z (hcollar sign j hz)
    retained_buffer := fun sign j i z hji hz =>
      geometry.retained_buffer sign j i z hji (hdomain sign j hz)
    side_buffer := fun sign j z hz => geometry.side_buffer sign j z (hfringe sign j hz)
    later_ratio := fun sign j i l z hji hil hz =>
      geometry.later_ratio sign j i l z hji hil (hfringe sign j hz)
    later_join_cost := fun sign j i z hji hz =>
      geometry.later_join_cost sign j i z hji (hcollar sign j hz)
    exceptional_speed_bound := fun sign j hj z hz =>
      geometry.exceptional_speed_bound sign j hj z (hdomain sign j hz)
    exceptional_large_speed := fun sign j hj u hu hlarge =>
      geometry.exceptional_large_speed sign j hj u (horiginal sign j u hu) hlarge
    entering_boundary := fun sign j hj u hu =>
      geometry.entering_boundary sign j hj u (hstart.trans_lt hu)
    contours_nested := fun sign j hj u hu =>
      geometry.contours_nested sign j hj u (hstart.trans_lt hu)
    inward_positive := fun sign j z hz hside =>
      geometry.inward_positive sign j z (hdomain sign j hz) hside
    inward_buffer := fun sign j z hz hside =>
      geometry.inward_buffer sign j z (hdomain sign j hz) hside
    entering_overlap := by
      intro sign j hj z hz
      have hold := geometry.entering_overlap sign j hj (hcollar sign _ hz)
      exact ⟨hz.1.1, hold.2⟩
    fringe_overlap := by
      intro sign j hj z hz
      have hold := geometry.fringe_overlap sign j hj (hfringe sign _ hz)
      exact ⟨hz.1.1, hold.2⟩
    first_lower := fun j hj sign u hu =>
      geometry.first_lower j hj sign u (hstart.trans_lt hu)
    root_ray := fun j hj sign u hu =>
      ⟨hu, (geometry.root_ray j hj sign u (horiginal sign j u hu)).2⟩ }

/-- The lateral tail is exactly the original coupled domain cut by the
later real start. -/
theorem tailAngularGeometry_coupledDomain (geometry : AngularGeometry P)
    (p : Fin m) (start : ℝ) (hstart : geometry.commonStart ≤ start) (sign : Bool) :
    coupledDomain (tailAngularGeometry geometry start hstart) sign p =
      coupledDomain geometry sign p ∩ {z : ℂ | start < z.re} := by
  ext z
  constructor
  · rintro ⟨j, hjp, hband, hstop⟩
    refine ⟨⟨j, hjp, ⟨?_, hband.2⟩, hstop⟩, hband.1⟩
    rw [geometry.common_start]
    exact hstart.trans_lt hband.1
  · rintro ⟨⟨j, hjp, hband, hstop⟩, hcut⟩
    exact ⟨j, hjp, ⟨hcut, hband.2⟩, hstop⟩

/-- The same exact cut identity holds for the full union of both lateral
domains. -/
theorem tailAngularGeometry_fullCoupledDomain (geometry : AngularGeometry P)
    (p : Fin m) (start : ℝ) (hstart : geometry.commonStart ≤ start) :
    fullCoupledDomain (tailAngularGeometry geometry start hstart) p =
      fullCoupledDomain geometry p ∩ {z : ℂ | start < z.re} := by
  ext z
  constructor
  · rintro ⟨sign, hz⟩
    obtain ⟨hmem, hcut⟩ :=
      (tailAngularGeometry_coupledDomain geometry p start hstart sign).subset hz
    exact ⟨⟨sign, hmem⟩, hcut⟩
  · rintro ⟨⟨sign, hz⟩, hcut⟩
    exact ⟨sign, (tailAngularGeometry_coupledDomain geometry p start hstart sign).superset
      ⟨hz, hcut⟩⟩

/-- Moving the common start forwards is an actual finite angular
narrowing with every selected inner join retained. -/
noncomputable def tailAngularNarrowing (geometry : AngularGeometry P) (p : Fin m)
    (start : ℝ) (hstart : geometry.commonStart ≤ start) : AngularNarrowing geometry p where
  geometry := tailAngularGeometry geometry start hstart
  domains := by
    intro sign j z hz
    exact ⟨by rw [geometry.common_start]; exact hstart.trans_lt hz.1, hz.2⟩
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  coupled_subset := fun sign z hz =>
    ((tailAngularGeometry_coupledDomain geometry p start hstart sign).subset hz).1

/-- Root clipping followed by a later real start retains the original
selected joins and all angular controls. -/
noncomputable def rootClippedTailNarrowing (geometry : AngularGeometry P) (p : Fin m)
    (start : ℝ) (hstart : geometry.commonStart ≤ start) : AngularNarrowing geometry p where
  geometry := tailAngularGeometry (rootClippedGeometry geometry) start hstart
  domains := fun sign j z hz => rootClippedRoom_domain_subset geometry sign j
    ((tailAngularNarrowing (rootClippedGeometry geometry) p start hstart).domains sign j hz)
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  coupled_subset := fun sign z hz =>
    (rootClippedNarrowing geometry p).coupled_subset sign
      ((tailAngularGeometry_coupledDomain (rootClippedGeometry geometry) p start hstart sign).subset hz).1

end Hilbert16.Separation

#print axioms Hilbert16.Separation.tailAngularGeometry
#print axioms Hilbert16.Separation.tailAngularGeometry_coupledDomain
#print axioms Hilbert16.Separation.tailAngularGeometry_fullCoupledDomain
#print axioms Hilbert16.Separation.tailAngularNarrowing
#print axioms Hilbert16.Separation.rootClippedTailNarrowing
