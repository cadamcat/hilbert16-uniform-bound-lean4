import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitStage
/-!
# Letter systems from finite expressions

A terminal letter system is assembled from a regular argument graph and a
finite list of terminal expressions on an open domain: the expressions give
the transfer equation and the graph equations on the domain, and finitely
many strict margins, all regular on the domain.

Completeness of the domain is reduced to two complete chart systems pulled
back by linear maps and finitely many tail margins, each continuous at every
point where the charts and all earlier tail margins are admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {p a : ℕ}

/-- The expression data of a terminal letter system. -/
structure LetterExprData (L : TerminalPresentation (p + 4) a) where
  auxiliary : ℕ
  graph : RegularGraph (p + 4) auxiliary
  base : graph.base = L.arguments.base
  argumentSlot : Fin a ↪ Fin auxiliary
  outputSlot : Fin auxiliary
  argument_identity : ∀ x ∈ graph.base,
    (fun j => graph.branch x (argumentSlot j)) = L.arguments.branch x
  output_identity : ∀ x ∈ graph.base, graph.branch x outputSlot = L.outputCoordinate x
  callCount : ℕ
  call : Fin callCount → PrimitiveCall (p + (4 + auxiliary))
  domain : Set (Space (p + (4 + auxiliary)))
  domain_open : IsOpen domain
  equation : Fin (1 + auxiliary) → TerminalExpression call
  equation_regular : ∀ z ∈ domain, ∀ j, (equation j).RegularAt z
  equation_identity : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ domain → ∀ j,
      (equation j).eval (Fin.append parameter (Fin.append endpoint extra)) =
        Fin.append
          (fun _ : Fin 1 => extra outputSlot - L.kernel.transfer (fun j => extra (argumentSlot j)))
          (graph.equation (Fin.append (Fin.append parameter endpoint) extra)) j
  marginCount : ℕ
  margin : Fin marginCount → TerminalExpression call
  margin_regular : ∀ z ∈ domain, ∀ j, (margin j).RegularAt z
  margin_positive : ∀ z ∈ domain, ∀ j, 0 < (margin j).eval z
  complete : ∀ (z : ℕ → Space (p + (4 + auxiliary))) (b : Space (p + (4 + auxiliary))),
    (∀ k, z k ∈ domain) → Tendsto z atTop (𝓝 b) →
    (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ (margin j).eval (z k)) → b ∈ domain
  domain_graph : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ domain →
      Fin.append (Fin.append parameter endpoint) extra ∈ graph.ambient
  kernel_admissible : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ domain →
      (fun j => extra (argumentSlot j)) ∈ L.kernel.domain
  graph_points : ∀ parameter endpoint,
    Fin.append parameter endpoint ∈ graph.base →
      Fin.append parameter (Fin.append endpoint (graph.branch (Fin.append parameter endpoint))) ∈
        domain

namespace LetterExprData

variable {L : TerminalPresentation (p + 4) a} (X : LetterExprData L)

theorem eval_analytic {D c : ℕ} {P : Fin c → PrimitiveCall D} (E : TerminalExpression P)
    {U : Set (Space D)} (hU : IsOpen U) (hE : ∀ z ∈ U, E.RegularAt z) :
    AnalyticOnNhd ℝ E.eval U := fun z hz =>
  Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval E (hE z hz)

/-- The open system of the expression data. -/
def openSystem : OpenSystem p (4 + X.auxiliary) (1 + X.auxiliary) where
  domain := X.domain
  domain_open := X.domain_open
  equation := fun z j => (X.equation j).eval z
  equation_analytic := fun z hz => analyticAt_pi_iff.mpr fun j =>
    eval_analytic (X.equation j) X.domain_open (fun y hy => X.equation_regular y hy j) z hz
  marginCount := X.marginCount
  margin := fun j z => (X.margin j).eval z
  margin_analytic := fun j =>
    eval_analytic (X.margin j) X.domain_open (fun y hy => X.margin_regular y hy j)
  margin_positive := X.margin_positive
  positive_margin_complete := X.complete

/-- The terminal letter system of the expression data. -/
def toSystem : TerminalLetterSystem L where
  auxiliary := X.auxiliary
  graph := X.graph
  base := X.base
  argumentSlot := X.argumentSlot
  outputSlot := X.outputSlot
  argument_identity := X.argument_identity
  output_identity := X.output_identity
  system := X.openSystem
  terminal :=
    { callCount := X.callCount
      call := X.call
      equation := X.equation
      margin := X.margin
      equation_identity := fun _ _ => rfl
      margin_identity := fun _ _ _ => rfl
      equation_regular := X.equation_regular
      margin_regular := X.margin_regular }
  domain_graph := X.domain_graph
  kernel_admissible := X.kernel_admissible
  graph_points := X.graph_points
  equations := fun P e w hz => funext fun j => X.equation_identity P e w hz j

end LetterExprData

/-! ## Completeness of chart-and-margin domains -/

section Complete

variable {N a1 n1 m1 a2 n2 m2 T : ℕ}

/-- A domain cut out by two pulled-back chart systems and tail margins. -/
def chartMarginDomain (S1 : OpenSystem a1 n1 m1) (S2 : OpenSystem a2 n2 m2)
    (π1 : Space N →L[ℝ] Space (a1 + n1)) (π2 : Space N →L[ℝ] Space (a2 + n2))
    (t : Fin T → Space N → ℝ) : Set (Space N) :=
  {z | π1 z ∈ S1.domain ∧ π2 z ∈ S2.domain ∧ ∀ i, 0 < t i z}

/-- The margins of such a domain: chart margins, then tail margins. -/
def chartMarginVec (S1 : OpenSystem a1 n1 m1) (S2 : OpenSystem a2 n2 m2)
    (π1 : Space N →L[ℝ] Space (a1 + n1)) (π2 : Space N →L[ℝ] Space (a2 + n2))
    (t : Fin T → Space N → ℝ) (z : Space N) : Space (S1.marginCount + (S2.marginCount + T)) :=
  Fin.append (fun j => S1.margin j (π1 z)) (Fin.append (fun j => S2.margin j (π2 z)) (fun i => t i z))

/-- Tail margins whose continuity only needs the charts and earlier margins
give a positive-margin complete domain. -/
theorem chartMarginDomain_complete (S1 : OpenSystem a1 n1 m1) (S2 : OpenSystem a2 n2 m2)
    (π1 : Space N →L[ℝ] Space (a1 + n1)) (π2 : Space N →L[ℝ] Space (a2 + n2))
    (t : Fin T → Space N → ℝ)
    (ht : ∀ i (b : Space N), π1 b ∈ S1.domain → π2 b ∈ S2.domain →
      (∀ j : Fin T, j < i → 0 < t j b) → ContinuousAt (t i) b)
    (z : ℕ → Space N) (b : Space N) (hz : ∀ k, z k ∈ chartMarginDomain S1 S2 π1 π2 t)
    (hlim : Tendsto z atTop (𝓝 b))
    (hm : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ chartMarginVec S1 S2 π1 π2 t (z k) j) :
    b ∈ chartMarginDomain S1 S2 π1 π2 t := by
  have h1 : π1 b ∈ S1.domain := by
    refine S1.positive_margin_complete (fun k => π1 (z k)) (π1 b) (fun k => (hz k).1)
      ((π1.continuous.tendsto b).comp hlim) fun j => ?_
    obtain ⟨c, hc, hck⟩ := hm (Fin.castAdd _ j)
    exact ⟨c, hc, fun k => by simpa [chartMarginVec] using hck k⟩
  have h2 : π2 b ∈ S2.domain := by
    refine S2.positive_margin_complete (fun k => π2 (z k)) (π2 b) (fun k => (hz k).2.1)
      ((π2.continuous.tendsto b).comp hlim) fun j => ?_
    obtain ⟨c, hc, hck⟩ := hm (Fin.natAdd _ (Fin.castAdd _ j))
    exact ⟨c, hc, fun k => by simpa [chartMarginVec] using hck k⟩
  refine ⟨h1, h2, fun i => ?_⟩
  refine WellFoundedLT.induction (motive := fun i => 0 < t i b) i fun i ih => ?_
  have hc : ContinuousAt (t i) b := ht i b h1 h2 fun j hj => ih j hj
  obtain ⟨c, hc0, hck⟩ := hm (Fin.natAdd _ (Fin.natAdd _ i))
  have hck' : ∀ k, c ≤ t i (z k) := fun k => by simpa [chartMarginVec] using hck k
  have hlim' : Tendsto (fun k => t i (z k)) atTop (𝓝 (t i b)) := hc.tendsto.comp hlim
  exact lt_of_lt_of_le hc0 (ge_of_tendsto hlim' (Eventually.of_forall hck'))

end Complete

#print axioms LetterExprData.toSystem
#print axioms chartMarginDomain_complete

end Hilbert16.TerminalAnnuli
