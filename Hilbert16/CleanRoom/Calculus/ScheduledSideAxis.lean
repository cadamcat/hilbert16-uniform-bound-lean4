import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideJet
import Hilbert16.CleanRoom.Calculus.ScheduledSideRay
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
/-! # A real bound for the analytic correction on each ray

The actual jet is eventually bounded on the ray. The correction
is continuous up to its left edge, so a compact interval accounts
for the initial segment.
Source: `03-separation.tex:435–481,799–899,1335–1374`,
`04-calculus.tex:46–77,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {w : List (ComplexDerivativeSlot (n + k))} {p : Fin m}
  {T : PacketTest F n b R} {a : ℝ} {g : ℂ → ℂ}

theorem sideAxisCompact (past : T.geometry.commonStart < a) (hol : DiffContOnCl ℂ g (sideCut T p a))
    (bounded : ∃ B, ∀ᶠ u : ℝ in atTop, ‖g (u : ℂ)‖ ≤ B) :
    ∃ B, ∀ z ∈ sideCut T p a, z.im = 0 → ‖g z‖ ≤ B := by
  obtain ⟨B, small⟩ := bounded
  obtain ⟨b, later⟩ := eventually_atTop.mp small
  have maps : MapsTo Complex.ofReal (Ioi a) (sideCut T p a) := by
    intro u hu
    have lt := past.trans hu
    refine ⟨⟨lt, ?_⟩, hu⟩
    intro s
    let B := T.geometry.room s p
    have started : B.start < u := by unfold B; rwa [T.geometry.common_start]
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    change 0 < B.side u
    linarith [(B.collar_small u started).1, (B.ordered u started).2.1,
      B.collar_positive u started, B.side_positive u started]
  have cl := maps.closure Complex.continuous_ofReal
  rw [closure_Ioi] at cl
  have cont : ContinuousOn (fun u : ℝ => g (u : ℂ)) (Icc a b) :=
    hol.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hu => cl hu.1)
  obtain ⟨D, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨max D B, ?_⟩
  intro z hz real
  have eq : (z.re : ℂ) = z := Complex.ext rfl (by rw [real, Complex.ofReal_im])
  rw [← eq]
  rcases le_total z.re b with h|h
  · exact (bound _ ⟨le_of_lt hz.2, h⟩).trans (le_max_left _ _)
  · exact (later z.re h).trans (le_max_right _ _)

theorem sideAxis (regime : PacketRegimeWitness C) (read : AtlasFarReads V.chart C.toPacketAtlas)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (hw : w ∈ R.derivatives) (i : ι) (E : PacketEvaluation C (A.test i))
    (mark : E.lift = V.mark (A.test i).path.freeLog)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (past : (A.test i).geometry.commonStart < a)
    (hol : DiffContOnCl ℂ g (sideCut (A.test i) p a))
    (near : (JetWeight.ordinary F p).Near E w a 1 g) :
    ∃ B, ∀ z ∈ sideCut (A.test i) p a, z.im = 0 → ‖g z‖ ≤ B := by
  let T := A.test i
  obtain ⟨M, small⟩ := sideRay regime read tuned labels hw i E mark
  obtain ⟨D, _, term⟩ := terminalJet_bound C coeff w
  refine sideAxisCompact past hol ⟨1 + (M + D), ?_⟩
  filter_upwards [small, eventually_gt_atTop a] with u hu late
  have cut : T.workingAnchor - R.backstep < u := by rw [← T.geometry_backstep]; exact past.trans late
  have room := T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true cut
  have sign : wedgeSign (u : ℂ) = true := by simp [wedgeSign]
  have le : C.firstBand ≤ p := Fin.le_def.mpr (by rw [C.firstBand_zero]; exact Nat.zero_le _)
  have close := near C.firstBand le (u : ℂ) late.le (by rw [sign]; exact room)
    (fun _ => by rw [sign]; simp only [signedHeight, Complex.ofReal_im, mul_zero]
                 exact ((T.geometry.room true C.firstBand).collar_small _ room.1).1.le)
  rw [sign] at close
  simp only [JetWeight.error, JetWeight.ordinary, one_mul, jetError] at close
  exact (norm_le_norm_sub_add _ _).trans (add_le_add close
    ((norm_sub_le _ _).trans (add_le_add hu (term T true C.firstBand _ room))))

#print axioms sideAxis

end Hilbert16.CleanRoom.Route
