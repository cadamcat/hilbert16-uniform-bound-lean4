import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary Taylor bounds at the original independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y Z : Endpoint source}

/-- The top derivative has its nonzero ordinary limit along any
tracked sequence of inputs of the normalized directional chart. -/
theorem Endpoint.NormalizedDirection.top_jet_tracking {parent p : ℕ} {z : Fin Y.n}
    (h : Y.NormalizedDirection parent z p) {x : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ}
    (track : Tracks Y.anchors.point Y.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a))
      atTop (𝓝 c) := by
  obtain ⟨_,g,an,coeff,_,top⟩ := h
  let f : Y.Expression := (PacketFormula.deriv z)^[p] (.base (Fin.last Y.d))
  let c := ambientJet (List.replicate p z) g Y.b
  have hc : c ≠ 0 := by
    change ambientJet (List.replicate p z) g Y.b ≠ 0
    rwa [ambientJet_replicate an]
  refine ⟨c,hc,?_⟩
  have lim := Y.history.derivative_power_tracking (Fin.last Y.d) z g an coeff p track inside
  refine lim.congr fun a => ?_
  simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval]

private theorem coordinateLine_mem_segment {D : ℕ} (j : Fin D) (x : Space D)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α,β,ha,hb,sum,eq⟩ := ht
  simp only [smul_zero,zero_add,smul_eq_mul] at eq
  refine ⟨α,β,ha,hb,sum,?_⟩
  funext l
  simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [← eq]
  linear_combination x l * sum

/-- Uniform differentiated bounds on the interval joining the actual
center input and the original physical anchor on its own clock. -/
theorem Endpoint.Earlier.physical_line_bounds (prior : Y.Earlier Z) (z : Fin Y.n)
    (same : ∀ a (q : Fin (Y.n+Y.k)), q ≠ Fin.castAdd Y.k z →
      Y.inputAt Z prior (Z.anchors.point a) q = Y.anchors.point (Y.indexAt Z prior a) q)
    (p : ℕ) :
    let x := Y.inputAt Z prior ∘ Z.anchors.point
    let y := Y.anchors.point ∘ Y.indexAt Z prior
    let h (a : ℕ) := y a (Fin.castAdd Y.k z) - x a (Fin.castAdd Y.k z)
    (∀ a, coordinateLine (Fin.castAdd Y.k z) (x a) 1 (h a) = y a) ∧
      Tendsto h atTop (𝓝 0) ∧
      ∃ K : ℝ, ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
        coordinateLine (Fin.castAdd Y.k z) (x a) 1 t ∈ (Y.slots (Fin.last Y.d)).core.realDomain ∧
        |ambientJet (List.replicate (p+1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (coordinateLine (Fin.castAdd Y.k z) (x a) 1 t)| ≤ K := by
  dsimp only
  let x := Y.inputAt Z prior ∘ Z.anchors.point
  let y := Y.anchors.point ∘ Y.indexAt Z prior
  let j := Fin.castAdd Y.k z
  let h (a : ℕ) := y a j - x a j
  have endpoint (a : ℕ) : coordinateLine j (x a) 1 (h a) = y a := by
    funext l
    by_cases eq : l = j
    · subst l
      simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,one_mul,mul_one,h]
      ring
    · simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne eq,smul_eq_mul,one_mul,mul_zero,add_zero]
      exact same a l eq
  have tr := prior.tracks_anchors
  have near : Tendsto (fun a => y a - x a) atTop (𝓝 0) := by
    have d := tr.tendsto_sub Y.anchors.ordinary_converges
    simpa only [x,y,Function.comp_apply,neg_sub,neg_zero] using d.neg
  have small : Tendsto h atTop (𝓝 0) := (continuous_apply j).continuousAt.tendsto.comp near
  have free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    refine Eventually.of_forall fun a j' => ?_
    have ne : Fin.natAdd Y.n j' ≠ j := by
      intro eq
      have read := congrArg Fin.val eq
      have lt := z.isLt
      simp [j] at read
      omega
    exact (same a _ ne).symm
  have inside : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain :=
    Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a)
  let f : Y.Expression := .base (Fin.last Y.d)
  obtain ⟨r,K,hr,_,bound⟩ := Y.history.words_near f rfl (Y.history.positive _) (p+1) 1
  have seg := tr.segment_near inside free near hr
  refine ⟨endpoint,small,K,?_⟩
  have domain : (Y.slots (Fin.last Y.d)).core.realDomain = Y.field.core.realDomain :=
    Y.history.ready.2.2.2 _
  filter_upwards [seg,tr.1.eventually bound] with a hs hb t ht
  have mem := coordinateLine_mem_segment j (x a) ht
  rw [endpoint] at mem
  obtain ⟨dom,ord,close⟩ := hs _ mem
  have slotDom : coordinateLine j (x a) 1 t ∈ (Y.slots (Fin.last Y.d)).core.realDomain := domain ▸ dom
  refine ⟨slotDom,?_⟩
  exact hb _ slotDom ord close _ (by simp)

#print axioms Endpoint.NormalizedDirection.top_jet_tracking
#print axioms Endpoint.Earlier.physical_line_bounds

end Hilbert16.CleanRoom
