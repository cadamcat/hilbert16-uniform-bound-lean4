import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.AnalyticQuotientData
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Systems

/-!
# `LiftedGeneratorJets`

One declaration of `Hilbert16.Blueprint.Matching.Clearing`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

end OpenSystem.Expression

/-- A finite collection of old independent generator jets has actual rational
analytic representations after one exact graph enlargement. These are jets
in the old ambient coordinates, not derivatives of their pullbacks.
Source: 11-counting.tex:551–666; 10-terminal.tex:846–946. -/
structure LiftedGeneratorJets {a n m extra k : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (H : RegularGraph (a + n + extra) k)
    (b : Space ((a + n + extra) + k)) where
  neighborhood : Set (Space ((a + n + extra) + k))
  neighborhood_open : IsOpen neighborhood
  contains : b ∈ neighborhood
  graph_analytic : AnalyticAt ℝ H.equation b
  equationJet : ∀ j : Fin m, ∀ word : List (Fin (a + n + extra)),
    word.length ≤ G.demandOrder → AnalyticQuotientData b
  marginJet : ∀ j : Fin S.marginCount, ∀ word : List (Fin (a + n + extra)),
    word.length ≤ G.demandOrder → AnalyticQuotientData b
  equation_identity : ∀ j word hw x, x ∈ G.domain → x ∈ H.base →
    Fin.append x (H.branch x) ∈ neighborhood →
    (equationJet j word hw).denominator (Fin.append x (H.branch x)) ≠ 0 ∧
      independentJet word (fun y => S.equation (S.original extra y) j) x =
        (equationJet j word hw).numerator (Fin.append x (H.branch x)) /
          (equationJet j word hw).denominator (Fin.append x (H.branch x))
  margin_identity : ∀ j word hw x, x ∈ G.domain → x ∈ H.base →
    Fin.append x (H.branch x) ∈ neighborhood →
    (marginJet j word hw).denominator (Fin.append x (H.branch x)) ≠ 0 ∧
      independentJet word (fun y => S.margin j (S.original extra y)) x =
        (marginJet j word hw).numerator (Fin.append x (H.branch x)) /
          (marginJet j word hw).denominator (Fin.append x (H.branch x))
