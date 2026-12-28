import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinaryJet
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-! # Ambient ordinary jets on a common packet room -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A cofinal restriction of the original field and its actual ambient jet
share the entire real room. Differentiation precedes every graph restriction.
Source: 04-calculus.tex:356–402; 05-elimination.tex:710–724. -/
structure OrdinaryJetPacket {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    (P : RealPacketField Tag F (n + 1) 0) (limit : OrdinaryPacketLimit P)
    (A : PacketRegimeWitness P.core) (order : ℕ) where
  base : RealPacketField Tag F (n + 1) 0
  base_positive : base.Positive
  base_flag : SamePacketFlag P base
  restriction : PacketRestriction P.core base.core
  inclusion : RealPacketMap P base
  inclusion_formula : ∀ x, inclusion.map x = x
  baseLimit : OrdinaryPacketLimit base
  base_limit : baseLimit.value =ᶠ[𝓝 0] limit.value
  derivative : RealPacketField Tag F (n + 1) 0
  derivative_positive : derivative.Positive
  derivative_flag : SamePacketFlag base derivative
  derivative_room : base.core.realDomain ⊆ derivative.core.realDomain
  derivative_value : ∀ x ∈ base.core.realDomain,
    derivative.value x = lastOrdinaryJet order base.value x
  derivativeLimit : OrdinaryPacketLimit derivative
  derivative_limit : derivativeLimit.value =ᶠ[𝓝 0]
    ambientJet (List.replicate order (Fin.last n)) baseLimit.value
  /-- The selected base restriction and derivative iteration retain the
  construction of their original input. These concern the same packet fields,
  not fields identified only by a real-value formula.
  Source: `04-calculus.tex:210–241,356–402`; `05-elimination.tex:710–724`. -/
  base_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe P → Hilbert16.RetestCompatibility.SourceFieldRecipe base
  derivative_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe P → Hilbert16.RetestCompatibility.SourceFieldRecipe derivative
  anchors : PacketRegimeWitness base.core
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_hit : ∀ q, anchors.point q = A.point (subsequence q)
  /-- The base anchors are a tail of the given anchors: differentiation and the
  cofinal restriction keep the anchor sequence and only drop finitely many
  early anchors.
  Source: `05-elimination.tex:43–44,710–724`. -/
  subsequence_tail : ∃ s₀, ∀ q, subsequence q = q + s₀

end Elimination
end Hilbert16.Blueprint
