import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Extension
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Joining
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Powers
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Rescaling
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Regular positive root graphs on the original positive domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

private theorem append_empty_left (u : Space 0) (v : Space 1) : Fin.append u v = v := by
  funext i
  have hi : i = 0 := by apply Fin.ext; omega
  subst i
  exact Fin.append_right u v 0

private theorem append_empty_right {n : ℕ} (u : Space n) (v : Space 0) : Fin.append u v = u := by
  funext i
  exact Fin.append_left u v i

theorem polynomial_graph_rationalPower {d calls : ℕ} (P : Fin calls → PrimitiveCall d)
    (U : Set (Space d)) (hU : IsOpen U) (j : Fin d) (q : ℚ)
    (hpos : ∀ x ∈ U, 0 < x j) :
    ∃ extra, ∃ C : PolynomialGraph P U extra,
      ∃ p, C.Represents p (fun x => Real.rpow (x j) (q : ℝ)) := by
  let B := PolynomialGraph.empty P U hU
  let F := fun z : Space (d+0) => fun _ : Fin 1 => Real.rpow (z (Fin.castAdd 0 j)) (q : ℝ)
  have hF : AnalyticOnNhd ℝ F B.graph.ambient := by
    intro z hz
    apply AnalyticAt.pi
    intro i
    apply Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (TerminalExpression.rationalPower (P := fun k => prefixCall 0 (P k)) (Fin.castAdd 0 j) q)
    exact hpos _ (B.ambient_base z hz)
  let E := terminalAnalyticGraphExtension B.graph F hF
  have hbranch (x : Space d) : E.branch x = F x := by
    change Fin.append (B.graph.branch x) (F (Fin.append x (B.graph.branch x))) = F x
    rw [append_empty_left (B.graph.branch x), append_empty_right]
  have hequation (z : Space (d+1)) : E.equation z =
      terminalExtensionNewProjection d 0 1 z - F (terminalExtensionOldProjection d 0 1 z) := by
    exact append_empty_left (B.graph.equation (terminalExtensionOldProjection d 0 1 z))
      (terminalExtensionNewProjection d 0 1 z - F (terminalExtensionOldProjection d 0 1 z))
  have hbase (z : Space (d+1)) (hz : z ∈ E.ambient) : firstBlockCLM d 1 z ∈ U := by
    have hh := B.ambient_base (terminalExtensionOldProjection d 0 1 z) hz
    rw [← oldProjection_eq] at hh
    change (fun i => z (leftIndex d 0 1 (Fin.castAdd 0 i))) ∈ U at hh
    change (fun i => z (Fin.castAdd 1 i)) ∈ U
    simpa only [leftIndex_old] using hh
  let slot : Fin (d+1) := Fin.natAdd d 0
  have ht : ∀ x ∈ E.base, 0 < Fin.append x (E.branch x) slot := by
    intro x hx
    rw [hbranch]
    change 0 < Fin.append x (F x) (Fin.natAdd d 0)
    rw [Fin.append_right]
    exact Real.rpow_pos_of_pos (hpos x hx) (q : ℝ)
  let H := terminalRegularGraphWithin E {z | 0 < z slot}
    (isOpen_lt continuous_const (continuous_apply slot)) ht
  let b := fun z : Space (d+1) => Real.rpow (z (Fin.castAdd 1 j)) (q : ℝ)
  let m := fun z : Space (d+1) => fun _ : Fin 1 =>
    z (Fin.castAdd 1 j) ^ (-q.num).toNat * rootFactor q.den (b z) (z slot)
  have hb (z : Space (d+1)) (hz : z ∈ H.ambient) : 0 < z (Fin.castAdd 1 j) :=
    hpos (firstBlockCLM d 1 z) (hbase z hz.1)
  have hm : AnalyticOnNhd ℝ m H.ambient := by
    intro z hz
    apply AnalyticAt.pi
    intro i
    have hc : AnalyticAt ℝ (fun z : Space (d+1) => z (Fin.castAdd 1 j)) z :=
      (ContinuousLinearMap.proj (Fin.castAdd 1 j) : Space (d+1) →L[ℝ] ℝ).analyticAt z
    have hy : AnalyticAt ℝ (fun z : Space (d+1) => z slot) z :=
      (ContinuousLinearMap.proj slot : Space (d+1) →L[ℝ] ℝ).analyticAt z
    have hbr : AnalyticAt ℝ b z :=
      Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
        (TerminalExpression.rationalPower (P := fun k => prefixCall 1 (P k)) (Fin.castAdd 1 j) q) (hb z hz)
    exact (hc.pow _).mul (rootFactor_analyticAt q.den b _ z hbr hy)
  have hm0 : ∀ z ∈ H.ambient, ∀ i, m z i ≠ 0 := by
    intro z hz i
    exact (mul_pos (pow_pos (hb z hz) _)
      (rootFactor_pos q.pos (Real.rpow_pos_of_pos (hb z hz) _) hz.2)).ne'
  let G := rescaleGraph H m hm hm0
  let xp : AtomPolynomial (fun k => prefixCall 1 (P k)) := .atom (.coordinate (Fin.castAdd 1 j))
  let yp : AtomPolynomial (fun k => prefixCall 1 (P k)) := .atom (.coordinate slot)
  let eq := (AtomPolynomial.mul (xp.pow (-q.num).toNat) (yp.pow q.den)).sub (xp.pow q.num.toNat)
  have heq : ∀ z ∈ G.ambient, eq.eval z = G.equation z 0 := by
    intro z hz
    have hr := rationalPower_root_identity q (hb z hz)
    have hf := rootFactor_identity q.den (b z) (z slot)
    simp only [eq, AtomPolynomial.eval_sub, AtomPolynomial.eval, AtomPolynomial.eval_pow]
    change z (Fin.castAdd 1 j) ^ (-q.num).toNat * z slot ^ q.den -
      z (Fin.castAdd 1 j) ^ q.num.toNat = G.equation z 0
    have hraw : G.equation z 0 = m z 0 * (z slot - b z) := by
      change m z 0 * E.equation z 0 = _
      rw [hequation]
      simp only [Pi.sub_apply, F, b, slot, terminalExtensionNewProjection,
        terminalExtensionOldProjection, terminalAppendCLM_apply,
        ContinuousLinearMap.comp_apply, lastBlockCLM, firstBlockCLM,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Fin.append_left]
      congr 2
    rw [hraw]
    change _ = (z (Fin.castAdd 1 j) ^ (-q.num).toNat * rootFactor q.den (b z) (z slot)) * (z slot-b z)
    rw [mul_assoc, hf]
    change _ = z (Fin.castAdd 1 j) ^ (-q.num).toNat *
      (z slot ^ q.den - Real.rpow (z (Fin.castAdd 1 j)) (q : ℝ) ^ q.den)
    rw [← hr]
    ring
  let C : PolynomialGraph P U 1 := {
    graph := G
    base := rfl
    ambient_base := fun z hz => hbase z hz.1
    equation := fun _ => eq
    regular := by
      intro z hz i
      exact ⟨⟨AtomPolynomial.regular_pow xp _ trivial,
        AtomPolynomial.regular_pow yp _ trivial⟩, trivial,
        AtomPolynomial.regular_pow xp _ trivial⟩
    identity := by intro z hz i; have hi : i = 0 := Subsingleton.elim _ _; subst i; exact heq z hz }
  refine ⟨1, C, yp, fun _ _ => trivial, ?_⟩
  intro x hx
  change Fin.append x (E.branch x) slot = _
  rw [hbranch]
  change Fin.append x (F x) (Fin.natAdd d 0) = _
  rw [Fin.append_right]
  rfl

end Hilbert16.RawPackets.TerminalAtomicAssembly
