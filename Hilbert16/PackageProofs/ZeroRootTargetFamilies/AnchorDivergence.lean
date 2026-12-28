import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Divergence of the original working anchors

Source: 02-flags.tex:288–350; 04-calculus.tex:704–794.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Fix the smallest node of the zeroth family member; smallest_last makes
it the smallest node of every member. The family's logarithm comparison at
that node diverges at the anchors. Each anchor is after path.start, so
smallest_log identifies the comparison with exp(workingAnchor).
Compose with Real.tendsto_log_atTop and simplify Real.log_exp.
Source: 02-flags.tex:288–350; 04-calculus.tex:704–794. -/
theorem anchor_tendsto_atTop
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {targets : PacketTargets C R} {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests targets expressions) :
    Tendsto (fun q => (I.family.test q).workingAnchor) atTop atTop := by
  set j₀ := (I.family.test 0).path.smallestNode
  have hnode (q : ℕ) : (I.family.test q).path.smallestNode = j₀ := by
    ext
    have hq := (I.family.test q).path.smallest_last
    have h0 := (I.family.test 0).path.smallest_last
    omega
  obtain ⟨e, he, he_eq⟩ := I.family.logarithm_comparisons j₀
  have hfar := I.anchors_far e he
  have heval (q : ℕ) :
      e.1.eval (I.family.test q).path (I.family.test q).workingAnchor =
        Real.exp ((I.family.test q).workingAnchor) := by
    rw [he_eq]
    dsimp [RateExpression.eval]
    rw [← hnode q]
    have hu : (I.family.test q).path.start < (I.family.test q).workingAnchor :=
      (I.family.test q).path.anchor_after_start.trans_le
        (I.family.test q).working_anchor_after_tuning
    exact (I.family.test q).path.smallest_log _ hu
  have hexp : Tendsto (fun q => Real.exp ((I.family.test q).workingAnchor)) atTop atTop :=
    (tendsto_congr heval).mp hfar
  have hlog := Real.tendsto_log_atTop.comp hexp
  have hcomp : (Real.log ∘ fun q => Real.exp ((I.family.test q).workingAnchor)) =
      (fun q => (I.family.test q).workingAnchor) := by
    ext q
    exact Real.log_exp _
  exact hcomp ▸ hlog


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
