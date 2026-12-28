import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialShiftedSideLevelTwo
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.MonoRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # A continuous side with a small defining-function correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Adding a continuous real correction of at most one hundredth to the
side barrier gives a continuous side between the same phase levels. The
new side lies at or above the uncorrected side.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_exists_shifted_side
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      T.lroot sign j 1 u < r u ∧ r u < T.lroot sign j 2 u ∧ T.side sign j u ≤ r u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u (r u))).re + shift u = 0 := by
  let barrier (u t : ℝ) := ((D sign j).barrier j T.w T.K (atHeight sign u t)).re
  let lo := T.lroot sign j 1
  let hi := T.lroot sign j 2
  have ordered (u : ℝ) (hu : T.S0 < u) : lo u < hi u := T.lroot_lt sign j (by decide) hu
  have anti (u : ℝ) (hu : T.S0 < u) : StrictAntiOn (barrier u) (Icc (lo u) (hi u)) :=
    barrier_strictAntiOn (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
      (T.ε_pos j).le sign j T.hK2 T.hK4 (fun t ht => T.window_props sign j hu ht)
  let corrected (u t : ℝ) := -(barrier u t + shift u)
  have continuousAtCorrected (u t : ℝ) (hu : T.S0 < u) (lower : lo u ≤ t) (upper : t ≤ hi u) :
      ContinuousAt (fun p : ℝ × ℝ => corrected p.1 p.2) (u, t) := by
    have window := T.window_props sign j hu ⟨lower, upper⟩
    have mem := mem_det H sign j (T.start_lt hu) (in_range (T.reg hu) T.hw window.1)
    have h := barrier_re_continuousAt₂ (D sign j) sign j T.w T.K mem (T.slit_of_range hu sign j window.1)
    have shifted : Continuous (fun p : ℝ × ℝ => shift p.1) := continuousShift.comp continuous_fst
    exact (h.add shifted.continuousAt).neg
  have strictCorrected (u : ℝ) (hu : T.S0 < u) : StrictMonoOn (corrected u) (Icc (lo u) (hi u)) := by
    intro a ha b hb hab
    have h := anti u hu ha hb hab
    change -(barrier u a + shift u) < -(barrier u b + shift u)
    linarith only [h]
  have signs (u : ℝ) (hu : T.S0 < u) :
      (corrected u (lo u) < 0 ∧ 0 < corrected u (hi u)) ∨
      (corrected u (lo u) > 0 ∧ 0 > corrected u (hi u)) := by
    left
    obtain ⟨oldLower, oldUpper, oldZero⟩ := T.side_spec sign j hu
    have lowerValue := anti u hu ⟨le_rfl, (ordered u hu).le⟩ ⟨oldLower.le, oldUpper.le⟩ oldLower
    have upperValue := initialSetup_barrier_level_two_lt_neg_one_hundredth T sign j hu
    change barrier u (T.side sign j u) = 0 at oldZero
    change barrier u (hi u) < -(1 / 100 : ℝ) at upperValue
    change -(barrier u (lo u) + shift u) < 0 ∧ 0 < -(barrier u (hi u) + shift u)
    constructor
    · linarith only [lowerValue, oldZero, (shiftBounds u hu).1]
    · linarith only [upperValue, (shiftBounds u hu).2]
  obtain ⟨r, root, continuousRoot⟩ := continuous_root (F := corrected) ordered
    (T.lroot_cont sign j 1) (T.lroot_cont sign j 2) continuousAtCorrected strictCorrected signs
  refine ⟨r, continuousRoot, fun u hu => ?_⟩
  obtain ⟨⟨lower, upper⟩, zero⟩ := root u hu
  have rootValue : barrier u (r u) + shift u = 0 := by
    change -(barrier u (r u) + shift u) = 0 at zero
    linarith only [zero]
  refine ⟨lower, upper, ?_, rootValue⟩
  obtain ⟨oldLower, oldUpper, oldZero⟩ := T.side_spec sign j hu
  by_contra! order
  have h := anti u hu ⟨lower.le, upper.le⟩ ⟨oldLower.le, oldUpper.le⟩ order
  change barrier u (T.side sign j u) = 0 at oldZero
  linarith only [h, oldZero, rootValue, (shiftBounds u hu).1]

#print axioms initialSetup_exists_shifted_side

end Hilbert16.FramePolynomial.ChartRoomAssembly
