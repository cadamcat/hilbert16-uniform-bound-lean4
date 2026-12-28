import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.CanonicalNativeChartTest
import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The slow backgrounds of the initial chart

The real backgrounds of the initial chart are bounded analytic functions of the ordinary input alone, so they have
bounded jets of every order along the strip tests in one neighbourhood of the ordinary point.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,695–709,751–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The initial chart has slow backgrounds of every order in one neighbourhood: they are bounded analytic functions of
the ordinary input. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,695–709,751–812`. -/
theorem RootFrame.slowBackgrounds_inOneRoom {C : RealFlagCoordinates F n b} {K : PacketCore Tag F n b}
    (h : RootFrame C K) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood K near ∧ ∀ J, JointGrowth.SlowBackgroundsIn K near J := by
  have tag := h.1
  subst tag
  obtain ⟨E, _, values⟩ := RootFrame.canonicalFrame h
  have own := realPart_neighbourhood K.ordinaryDomain_open K.ordinary_contains
  have room : RealNeighbourhood K (E.domain ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ K.ordinaryDomain}) :=
    ⟨E.domain_open.inter own.1, ⟨E.ball_domain b (mem_ball_self E.radius_positive), own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  refine ⟨_, room, fun J => ⟨0, ?_⟩⟩
  intro n₁ b₁ R₁ ι A _ _ _ O box compact fit range _
  obtain ⟨M, positive, controls⟩ := FlagChartExtension.controlledBackgrounds_on_strip E J O.width_positive compact
    (fit.trans inter_subset_left)
  refine ⟨M, ⟨[]⟩, positive, fun e he => absurd he List.not_mem_nil, ?_⟩
  intro i lower t before _ _ ray _ r a low
  obtain ⟨B, domain, _, reference, bound⟩ := controls (O.value i) (O.holomorphic i) (range i) r
  have jet := B.real_jet_bound a (low.trans (Nat.le_succ J)) t ⟨0, by
    rw [domain]
    change |((t : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).im| < O.width / 2
    simpa using half_pos O.width_positive⟩
  have germ : (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ))
      =ᶠ[𝓝 t] B.reference := by
    filter_upwards [eventually_gt_nhds before] with s past
    rw [reference, values _ (freePathInput_mem room fit range ray i past) r]
    change _ = E.background (O.value i (s : ℂ)) r
    rw [O.real_value]
    congr 1
    funext j
    simp only [freePathInput, Fin.append_left]
  have turn : realJet a (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ)) t =
      ((iteratedDeriv a (fun s : ℝ => K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r) t : ℝ) : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal a _) t
  have move : realJet a (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ)) t =
      realJet a B.reference t := by
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germ.iteratedDeriv_eq a
  rw [← move, turn, Complex.norm_real] at jet
  exact jet.trans bound

/-- The initial chart has slow backgrounds. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,695–709,751–812`. -/
theorem RootFrame.slowBackgrounds {C : RealFlagCoordinates F n b} {K : PacketCore Tag F n b} (h : RootFrame C K) :
    SlowBackgrounds K := by
  intro J
  obtain ⟨near, room, slow⟩ := h.slowBackgrounds_inOneRoom
  obtain ⟨jets, bound⟩ := slow J
  exact ⟨near, jets, room, bound⟩

#print axioms RootFrame.slowBackgrounds_inOneRoom
#print axioms RootFrame.slowBackgrounds

end Hilbert16.CleanRoom
