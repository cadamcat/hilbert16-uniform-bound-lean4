import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.TrialBandReads
/-! # The logarithms of a served chart at the targets of trials

At the points of far trials the logarithms of the chart are those of the served test, whose real backgrounds
have the jets of the reference. So a point below the side of a band of the reference lies inside the side
contour of the chart, for every smaller side weight and larger side power.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:36–54,114–147`; `04-calculus.tex:95–122,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The side barrier of one band in terms of the logarithms of all scales.
Source: `02-flags.tex:597–634`; `03-separation.tex:36–54`. -/
def logBarrier (f : Fin m → ℂ) (j : Fin m) (weight power : ℝ) : ℂ :=
  Complex.exp (f j) - (weight : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·), Complex.exp (f i) -
    Complex.exp (f j) / Complex.exp ((power : ℂ) * Complex.log (f j))

theorem barrier_eq_logBarrier {P : FreePath F} (D : BandDetermination P) (j : Fin m) (weight power : ℝ) (z : ℂ) :
    D.barrier j weight power z = logBarrier (fun l => D.logarithm l z) j weight power := rfl

/-- The logarithms of a chart at one determination lie inside the side contour of a band.
Source: `02-flags.tex:597–634`; `03-separation.tex:36–54,114–147`. -/
def InsideSide (C : PacketCore Tag F n b) (weight power : ℝ) (sign : Bool) (band : Fin m) (tag : Tag)
    (y : ComplexSpace (n + k)) : Prop :=
  ∃ f : ∀ l, RepresentativeAt (C.logarithm sign band l) tag y,
    0 < (f band).value.re ∧ 0 < (logBarrier (fun l => (f l).value) band weight power).re

/-- The side condition reads the logarithms of the chart only. -/
theorem InsideSide.of_logarithm {C D : PacketCore Tag F n b} {weight power : ℝ} {sign : Bool} {band : Fin m} {tag : Tag}
    {y : ComplexSpace (n + k)} (h : InsideSide C weight power sign band tag y) (same : D.logarithm = C.logarithm) :
    InsideSide D weight power sign band tag y := by
  unfold InsideSide
  rw [same]
  exact h

/-- The side condition is open. -/
theorem InsideSide.eventually {C : PacketCore Tag F n b} {weight power : ℝ} {sign : Bool} {band : Fin m} {tag : Tag}
    {y : ComplexSpace (n + k)} (h : InsideSide C weight power sign band tag y) :
    ∀ᶠ y' in 𝓝 y, InsideSide C weight power sign band tag y' := by
  obtain ⟨f, positive, inside⟩ := h
  have continuous (l : Fin m) : ContinuousAt ((C.logarithm sign band l).value (f l).representative) y :=
    ((C.logarithm sign band l).smooth (f l).representative).continuousOn.continuousAt
      (((C.logarithm sign band l).domain_open _).mem_nhds (f l).contains)
  have domains : ∀ᶠ y' in 𝓝 y, ∀ l, y' ∈ (C.logarithm sign band l).domain (f l).representative :=
    eventually_all.mpr fun l => ((C.logarithm sign band l).domain_open _).mem_nhds (f l).contains
  have slit : (C.logarithm sign band band).value (f band).representative y ∈ Complex.slitPlane := Or.inl positive
  have barrier : ContinuousAt (fun y' => (logBarrier (fun l => (C.logarithm sign band l).value (f l).representative y')
      band weight power).re) y := by
    refine Complex.continuous_re.continuousAt.comp ?_
    unfold logBarrier
    refine ((continuous band).cexp.sub (continuousAt_const.mul (tendsto_finsetSum _ fun l _ => (continuous l).cexp))).sub ?_
    refine (continuous band).cexp.div (continuousAt_const.mul ((continuous band).clog slit)).cexp (Complex.exp_ne_zero _)
  have real : ContinuousAt (fun y' => ((C.logarithm sign band band).value (f band).representative y').re) y :=
    Complex.continuous_re.continuousAt.comp (continuous band)
  filter_upwards [domains, real.eventually (lt_mem_nhds positive), barrier.eventually (lt_mem_nhds inside)] with y' h₁ h₂ h₃
  exact ⟨fun l => ⟨(f l).representative, h₁ l, (f l).same_lift⟩, h₂, h₃⟩

/-- The request at which a chart is read inside its sides: given join ceilings, a backstep beyond a given one and a
Taylor order of at least seven. -/
def sideRequest (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) : PacketRequest m n k b :=
  { (ExactZeroCharts.packet_request_nonempty m n k b).some with
    maximumJoinEpsilon := ceiling
    maximumJoinEpsilon_positive := ceiling0
    taylorOrder := max (ExactZeroCharts.packet_request_nonempty m n k b).some.taylorOrder 7
    backstep := max (ExactZeroCharts.packet_request_nonempty m n k b).some.backstep (β + 1)
    backstep_positive := (ExactZeroCharts.packet_request_nonempty m n k b).some.backstep_positive.trans_le
      (le_max_left _ _) }

/-- Two side requests agree before the ceiling: they differ at most in the angles and the backstep. -/
theorem sideRequest_sameBeforeCeiling (β β' : ℝ) {ceiling ceiling' : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j)
    (ceiling0' : ∀ j, 0 < ceiling' j) :
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).SameBeforeCeiling (sideRequest β' ceiling0') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A chart which serves one request on trials with jets to one order serves it on those with jets to a larger
order. -/
theorem ServesFrameAt.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} {W : PacketRequest m n k b} (serve : ServesFrameAt C mark order power W)
    (le : order ≤ order') : ServesFrameAt C mark order' power W := by
  obtain ⟨lead, lead0, serveAt⟩ := serve
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, opened, inside, families⟩ := serveAt W' same below
  refine ⟨near, side, jets, opened, inside, fun A weight joins jet taylor shorter angular tuned inner less powers near' X
    held fit => ?_⟩
  let X' : FrameTrials C near' order A := { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor shorter angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, path, start⟩ := admits κ index ready
  exact ⟨{ S with }, path, start⟩

/-- A chart which serves trials with jets to one order serves those with jets to a larger order, below the same
ceiling. -/
theorem ServesFrame.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (le : order ≤ order') :
    ServesFrame C mark order' power :=
  fun T => ⟨serve.ceiling T, serve.ceiling_positive T, fun W jet taylor below => (serve.at T W jet taylor below).raise le⟩

end Hilbert16.CleanRoom
