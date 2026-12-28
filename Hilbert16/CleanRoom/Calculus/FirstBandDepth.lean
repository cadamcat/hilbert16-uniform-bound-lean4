import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The depth of the first band below the real ray

Along a free path, the ordinary inputs and the times at which the free inputs of the path, together with the ordinary
input, lie in the first-band domains of the solved backgrounds and logarithms of both signs at the mark of the path form
an open set. Its depth at a real input is the distance to its complement, capped at one. It reads only the path, the
time and the real input, it is continuous, and it is positive wherever the real input lies in these domains. Every
ordinary input and time within the depth gives free inputs in the domains.
Source: `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The ordinary inputs and times at which the input along a path lies in the first-band domains of the solved
backgrounds and logarithms of both signs at the mark of the path. -/
def firstBandInputs (φ : ℂ → Fin k → ℂ) : Set (ComplexSpace n × ℂ) :=
  {p | ∀ sign l, Fin.append p.1 (fun l' => Complex.exp (φ p.2 l')) ∈
      liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand φ sign S.context.firstBand) ∩
      liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand φ sign S.context.firstBand)}

theorem firstBandInputs_open {φ : ℂ → Fin k → ℂ} (cont : Continuous φ) : IsOpen (G.firstBandInputs φ) := by
  have input : Continuous fun p : ComplexSpace n × ℂ => (Fin.append p.1 (fun l' => Complex.exp (φ p.2 l')) :
      ComplexSpace (n + k)) := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [Fin.append_right]
      exact Complex.continuous_exp.comp ((continuous_apply j).comp (cont.comp continuous_snd))
  have eq : G.firstBandInputs φ = ⋂ sign : Bool, ⋂ l : Fin m,
      (fun p : ComplexSpace n × ℂ => (Fin.append p.1 (fun l' => Complex.exp (φ p.2 l')) : ComplexSpace (n + k))) ⁻¹'
        (liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand φ sign S.context.firstBand) ∩
        liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand φ sign S.context.firstBand)) := by
    ext p
    simp only [firstBandInputs, mem_setOf_eq, mem_iInter, mem_preimage]
  rw [eq]
  exact isOpen_iInter_of_finite fun sign => isOpen_iInter_of_finite fun l =>
    ((liftedTagDomain_open _ _).inter (liftedTagDomain_open _ _)).preimage input

open Classical in
/-- The depth of the first-band domains along a path at a real input, capped at one. -/
def firstBandDepth (φ : ℂ → Fin k → ℂ) (t : ℝ) (x : Space (n + k)) : ℝ :=
  if (G.firstBandInputs φ)ᶜ.Nonempty then
    min 1 (infDist (Blueprint.complexify (packetOrdinaryInput x), (t : ℂ)) (G.firstBandInputs φ)ᶜ)
  else 1

theorem firstBandDepth_le_one (φ : ℂ → Fin k → ℂ) (t : ℝ) (x : Space (n + k)) : G.firstBandDepth φ t x ≤ 1 := by
  unfold firstBandDepth
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem firstBandDepth_nonneg (φ : ℂ → Fin k → ℂ) (t : ℝ) (x : Space (n + k)) : 0 ≤ G.firstBandDepth φ t x := by
  unfold firstBandDepth
  split_ifs
  · exact le_min zero_le_one infDist_nonneg
  · exact zero_le_one

theorem firstBandDepth_continuous (φ : ℂ → Fin k → ℂ) :
    Continuous fun p : ℝ × Space (n + k) => G.firstBandDepth φ p.1 p.2 := by
  by_cases h : (G.firstBandInputs φ)ᶜ.Nonempty
  · simp only [firstBandDepth, if_pos h]
    refine continuous_const.min (continuous_infDist_pt _ |>.comp ?_)
    refine (continuous_pi fun j => ?_).prodMk (Complex.continuous_ofReal.comp continuous_fst)
    exact Complex.continuous_ofReal.comp ((continuous_apply (Fin.castAdd k j)).comp continuous_snd)
  · simp only [firstBandDepth, if_neg h]
    exact continuous_const

/-- The depth is positive at a real input whose free inputs along the path lie in the domains. -/
theorem firstBandDepth_pos {φ : ℂ → Fin k → ℂ} (cont : Continuous φ) {t : ℝ} {x : Space (n + k)}
    (inside : (Blueprint.complexify (packetOrdinaryInput x), (t : ℂ)) ∈ G.firstBandInputs φ) :
    0 < G.firstBandDepth φ t x := by
  unfold firstBandDepth
  split_ifs with h
  · refine lt_min one_pos ((infDist_pos_iff_notMem_closure h).mp ?_)
    rw [(G.firstBandInputs_open cont).isClosed_compl.closure_eq]
    exact fun hc => hc inside
  · exact one_pos

/-- Every ordinary input and time within the depth of a real input give free inputs in the domains. -/
theorem firstBandDepth_tube (φ : ℂ → Fin k → ℂ) (t : ℝ) (x : Space (n + k)) {y : ComplexSpace n} {z : ℂ}
    (closeY : ‖y - Blueprint.complexify (packetOrdinaryInput x)‖ < G.firstBandDepth φ t x)
    (closeZ : ‖z - (t : ℂ)‖ < G.firstBandDepth φ t x) : (y, z) ∈ G.firstBandInputs φ := by
  by_contra outside
  have h : (G.firstBandInputs φ)ᶜ.Nonempty := ⟨_, outside⟩
  have depth : G.firstBandDepth φ t x ≤ infDist (Blueprint.complexify (packetOrdinaryInput x), (t : ℂ))
      (G.firstBandInputs φ)ᶜ := by
    unfold firstBandDepth
    rw [if_pos h]
    exact min_le_right _ _
  have bound := infDist_le_dist_of_mem (x := (Blueprint.complexify (packetOrdinaryInput x), (t : ℂ)))
    (show (y, z) ∈ (G.firstBandInputs φ)ᶜ from outside)
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at bound
  simp only at bound
  rw [norm_sub_rev] at closeY closeZ
  have : max ‖Blueprint.complexify (packetOrdinaryInput x) - y‖ ‖(t : ℂ) - z‖ < G.firstBandDepth φ t x :=
    max_lt closeY closeZ
  linarith

/-- A point above a real column, within the depth of its real input up to the drift of the ordinary test and inside the
first rooms of both signs, lies in the first band of both signs of the test. -/
theorem firstBandRoom_of_depth {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {t v D : ℝ} (D1 : 1 ≤ D)
    (drift : ‖T.ordinary.value ((t : ℂ) + Complex.I * (v : ℂ)) -
      Blueprint.complexify (T.ordinary.real_reference t)‖ ≤ D * |v|)
    (ordinary : (t : ℂ) + Complex.I * (v : ℂ) ∈ T.ordinary.domain)
    (rooms : ∀ sign, (t : ℂ) + Complex.I * (v : ℂ) ∈ (T.geometry.room sign S.context.firstBand).domain)
    (deep : |v| < G.firstBandDepth T.path.freeLog t (packetRealSourcePath T t) / D) :
    (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom T := by
  have D0 : 0 < D := lt_of_lt_of_le one_pos D1
  have scaled : D * |v| < G.firstBandDepth T.path.freeLog t (packetRealSourcePath T t) := by
    rw [lt_div_iff₀ D0] at deep
    linarith
  have ordinaryPart : packetOrdinaryInput (packetRealSourcePath T t) = T.ordinary.real_reference t := by
    funext j
    simp only [packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have closeY : ‖T.ordinary.value ((t : ℂ) + Complex.I * (v : ℂ)) -
      Blueprint.complexify (packetOrdinaryInput (packetRealSourcePath T t))‖ <
        G.firstBandDepth T.path.freeLog t (packetRealSourcePath T t) := by
    rw [ordinaryPart]
    exact drift.trans_lt scaled
  have closeZ : ‖((t : ℂ) + Complex.I * (v : ℂ)) - (t : ℂ)‖ <
      G.firstBandDepth T.path.freeLog t (packetRealSourcePath T t) := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : |v| ≤ D * |v| := le_mul_of_one_le_left (abs_nonneg _) D1
    linarith
  have inputs := G.firstBandDepth_tube T.path.freeLog t (packetRealSourcePath T t) closeY closeZ
  refine mem_iInter.mpr fun sign => ⟨⟨⟨ordinary, T.geometry.path_domain sign _ (rooms sign)⟩,
    mem_iInter.mpr fun l => (inputs sign l).1⟩, rooms sign, mem_iInter.mpr fun l => (inputs sign l).2⟩

/-- The real input of a column in the first band of both signs is inside the domains of the depth. -/
theorem firstBandInputs_of_room {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {t : ℝ}
    (inside : (t : ℂ) ∈ G.firstBandRoom T) :
    (Blueprint.complexify (packetOrdinaryInput (packetRealSourcePath T t)), (t : ℂ)) ∈
      G.firstBandInputs T.path.freeLog := by
  have ordinaryPart : Blueprint.complexify (packetOrdinaryInput (packetRealSourcePath T t)) = T.ordinary.value t := by
    have h := (mem_iInter.mp inside true).1.1.1
    rw [T.ordinary.real_agreement t h]
    funext j
    simp only [Blueprint.complexify, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  rw [ordinaryPart]
  intro sign l
  have h := mem_iInter.mp inside sign
  exact ⟨mem_iInter.mp h.1.2 l, mem_iInter.mp h.2.2 l⟩

/-- Along the real columns of a test whose ordinary domain contains the real line, the depth at the real input is
continuous in the time. -/
theorem firstBandDepth_realSource_continuous {Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    (real : ∀ t : ℝ, (t : ℂ) ∈ T.ordinary.domain) (φ : ℂ → Fin k → ℂ) :
    Continuous fun t : ℝ => G.firstBandDepth φ t (packetRealSourcePath T t) := by
  have ord : ∀ t : ℝ, Blueprint.complexify (packetOrdinaryInput (packetRealSourcePath T t)) = T.ordinary.value t := by
    intro t
    rw [T.ordinary.real_agreement t (real t)]
    funext j
    simp only [Blueprint.complexify, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have valueCont : Continuous fun t : ℝ => T.ordinary.value (t : ℂ) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (g := T.ordinary.value) (T.ordinary.holomorphic _ (real t)).continuousAt
      Complex.continuous_ofReal.continuousAt
  by_cases h : (G.firstBandInputs φ)ᶜ.Nonempty
  · simp only [firstBandDepth, if_pos h, ord]
    exact continuous_const.min ((continuous_infDist_pt _).comp (valueCont.prodMk Complex.continuous_ofReal))
  · simp only [firstBandDepth, if_neg h]
    exact continuous_const

end SheetGraph

#print axioms SheetGraph.firstBandDepth_realSource_continuous
#print axioms SheetGraph.firstBandRoom_of_depth
#print axioms SheetGraph.firstBandInputs_of_room
#print axioms SheetGraph.firstBandInputs_open
#print axioms SheetGraph.firstBandDepth_continuous
#print axioms SheetGraph.firstBandDepth_pos
#print axioms SheetGraph.firstBandDepth_tube

end Hilbert16.CleanRoom
