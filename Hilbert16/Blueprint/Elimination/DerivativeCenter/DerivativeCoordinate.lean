import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DerivativeCenter.InsertZeroWidth
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinaryJet
import Hilbert16.Blueprint.Elimination.DerivativeCenter.OrdinaryAffineMap
import Hilbert16.Blueprint.Elimination.DerivativeCenter.RemoveWidth
import Hilbert16.Blueprint.Elimination.DerivativeCenter.ReplaceLastOrdinary
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `DerivativeCoordinate`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A finite directional order, the actual derivative packet, its regular
inverse graph and the exact lower-dimensional center packet. The order is
`precedingOrder + 1`, avoiding truncated subtraction in derivative indices.
Source: `05-elimination.tex:710–748`. -/
structure DerivativeCoordinate {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space (n + 1)} (P : RealPacketField Tag F (n + 1) b)
    (limit : OrdinaryPacketLimit P) (A : PacketRegimeWitness P.core) where
  linear : Space (n + 1) ≃L[ℝ] Space (n + 1)
  precedingOrder : ℕ
  prepared : RealPacketField Tag F (n + 1) 0
  prepared_positive : prepared.Positive
  rotation : RealPacketMap P prepared
  rotation_formula : ∀ x ∈ prepared.core.realDomain, rotation.map x = ordinaryAffineMap b linear x
  preparedLimit : OrdinaryPacketLimit prepared
  prepared_limit : preparedLimit.value =ᶠ[𝓝 0] fun t => limit.value (b + linear t)
  lower_zero : ∀ j, j ≤ precedingOrder →
    ambientJet (List.replicate j (Fin.last n)) preparedLimit.value 0 = 0
  top_nonzero :
    ambientJet (List.replicate (precedingOrder + 1) (Fin.last n)) preparedLimit.value 0 ≠ 0
  derivative : RealPacketField Tag F (n + 1) 0
  derivative_positive : derivative.Positive
  derivative_flag : SamePacketFlag prepared derivative
  derivative_room : prepared.core.realDomain ⊆ derivative.core.realDomain
  derivative_value : ∀ x ∈ prepared.core.realDomain,
    derivative.value x = lastOrdinaryJet precedingOrder prepared.value x
  derivativeLimit : OrdinaryPacketLimit derivative
  derivative_limit : derivativeLimit.value =ᶠ[𝓝 0]
    ambientJet (List.replicate precedingOrder (Fin.last n)) preparedLimit.value
  /-- Retain the selected affine change, common-room restriction and ambient
  derivative iteration from the selected source input to these same two
  fields. A later rebase retains that input rather than inferring a packet
  construction from the rebase's value identity.
  Source: `04-calculus.tex:95–109,210–241,356–402`; `05-elimination.tex:710–724`. -/
  sourceInput : RealPacketField Tag F (n + 1) b
  prepared_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe sourceInput → Hilbert16.RetestCompatibility.SourceFieldRecipe prepared
  derivative_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe sourceInput → Hilbert16.RetestCompatibility.SourceFieldRecipe derivative
  CoordinateTag : Type
  coordinate : RealPacketField CoordinateTag F (n + 1) 0
  coordinate_positive : coordinate.Positive
  coordinateLimit : OrdinaryPacketLimit coordinate
  graph : RegularGraph ((n + 1) + k) 1
  graph_base : graph.base = coordinate.core.realDomain
  graph_equation : ∀ (x : Space ((n + 1) + k)) (z : Space 1),
    Fin.append x z ∈ graph.ambient →
      graph.equation (Fin.append x z) 0 =
        derivative.value (replaceLastOrdinary x (z 0)) - lastOrdinary x
  graph_argument : ∀ (x : Space ((n + 1) + k)) (z : Space 1),
    Fin.append x z ∈ graph.ambient → replaceLastOrdinary x (z 0) ∈ prepared.core.realDomain
  inverse : RealPacketMap prepared coordinate
  inverse_formula : ∀ x ∈ coordinate.core.realDomain,
    inverse.map x = replaceLastOrdinary x (graph.branch x 0)
  ordinary_regular : ∀ x ∈ coordinate.core.realDomain,
    Function.Bijective (fderiv ℝ (fun t : Space (n + 1) =>
      prepared.ordinaryInput (inverse.map (Fin.append t (coordinate.freeInput x))))
        (coordinate.ordinaryInput x))
  solved : RealPacketField CoordinateTag F (n + 1) 0
  solved_positive : solved.Positive
  solved_flag : SamePacketFlag coordinate solved
  solved_room : coordinate.core.realDomain ⊆ solved.core.realDomain
  solved_value : ∀ x ∈ coordinate.core.realDomain, solved.value x = graph.branch x 0
  solvedLimit : OrdinaryPacketLimit solved
  solved_limit_zero : solvedLimit.value 0 = 0
  /-- The same regular solve retains the recursive sources of the scalar
  and the solved coordinate from its prepared scalar and derivative inputs.
  Source: `04-calculus.tex:1068–1105`; `05-elimination.tex:264–268,310–332`. -/
  coordinate_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe prepared →
    Hilbert16.RetestCompatibility.SourceFieldRecipe derivative →
    Hilbert16.RetestCompatibility.SourceFieldRecipe coordinate
  solved_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe prepared →
    Hilbert16.RetestCompatibility.SourceFieldRecipe derivative →
    Hilbert16.RetestCompatibility.SourceFieldRecipe solved
  limiting_equation : ∀ᶠ t in 𝓝 0,
    derivativeLimit.value (Function.update t (Fin.last n) (solvedLimit.value t)) = t (Fin.last n)
  center : RealPacketField CoordinateTag F n 0
  center_positive : center.Positive
  centerLimit : OrdinaryPacketLimit center
  center_map : RealPacketMap coordinate center
  center_formula : ∀ x ∈ center.core.realDomain, center_map.map x = insertZeroWidth x
  center_free : center.core.freeDomain = coordinate.core.freeDomain
  center_limit : centerLimit.value =ᶠ[𝓝 0] fun y => coordinateLimit.value (Fin.snoc y 0)
  /-- The selected inverse followed by its literal zero section retains
  both old source inputs. Source: `05-elimination.tex:264–268,310–314,724–735`. -/
  center_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe prepared →
    Hilbert16.RetestCompatibility.SourceFieldRecipe derivative →
    Hilbert16.RetestCompatibility.SourceFieldRecipe center
  anchors : PacketRegimeWitness coordinate.core
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_hit : ∀ q, rotation.map (inverse.map (anchors.point q)) = A.point (subsequence q)
  /-- The exact anchors hit a tail of the given anchors (composition of the
  tails of the jet and inverse constructions).
  Source: `05-elimination.tex:43–44,710–735`. -/
  subsequence_tail : ∃ s₀, ∀ q, subsequence q = q + s₀
  centerAnchors : PacketRegimeWitness center.core
  centerSubsequence : ℕ → ℕ
  center_strictMono : StrictMono centerSubsequence
  center_projection : ∀ q, centerAnchors.point q = removeWidth (anchors.point (centerSubsequence q))
  /-- Every positive field on the flag and room of the prepared field pulls
  back, by the same inverse and zero-width section, to a positive field on the
  flag and the whole room of the center, with the composed limiting germ.
  Source: `04-calculus.tex:663–694,1089–1144`; `05-elimination.tex:255–260,710–735`. -/
  center_pullback : ∀ X : RealPacketField Tag F (n + 1) 0, X.Positive →
    SamePacketFlag prepared X → prepared.core.realDomain ⊆ X.core.realDomain →
    ∀ hlimit : OrdinaryPacketLimit X,
      ∃ c : RealPacketField CoordinateTag F n 0,
        c.Positive ∧ SamePacketFlag center c ∧ center.core.realDomain ⊆ c.core.realDomain ∧
          (∀ x ∈ center.core.realDomain, c.value x = X.value (inverse.map (center_map.map x))) ∧
          Nonempty (Hilbert16.RetestCompatibility.SourceFieldRecipe prepared →
            Hilbert16.RetestCompatibility.SourceFieldRecipe derivative →
            Hilbert16.RetestCompatibility.SourceFieldRecipe X →
            Hilbert16.RetestCompatibility.SourceFieldRecipe c) ∧
          ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun y =>
            hlimit.value (Function.update (Fin.snoc y 0) (Fin.last n)
              (solvedLimit.value (Fin.snoc y 0)))
  /-- Every positive field on the flag and room of the original field pulls
  back, by the same rotation and inverse, to a positive field on the flag and
  the whole room of the coordinate field, with the composed limiting germ;
  prepared formal support is kept.
  Source: `04-calculus.tex:95–109,1089–1144`;
  `05-elimination.tex:255–260,319–332,475–493,710–724`;
  formal support: `04-calculus.tex:175–181,245–289,623–648,1018–1075,1091–1105`. -/
  coordinate_pullback : ∀ X : RealPacketField Tag F (n + 1) b, X.Positive →
    SamePacketFlag P X → P.core.realDomain ⊆ X.core.realDomain →
    ∀ hlimit : OrdinaryPacketLimit X,
      ∃ c : RealPacketField CoordinateTag F (n + 1) 0,
        c.Positive ∧ SamePacketFlag coordinate c ∧
          coordinate.core.realDomain ⊆ c.core.realDomain ∧
          (∀ x ∈ coordinate.core.realDomain, c.value x = X.value (rotation.map (inverse.map x))) ∧
          (∀ sign (ν : Retest.FlagExponent m),
            (∀ μ, μ < ν → (X.core.tree.array sign).coeff μ = 0) →
              ∀ μ, μ < ν → (c.core.tree.array sign).coeff μ = 0) ∧
          ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun t =>
            hlimit.value (b + linear (Function.update t (Fin.last n) (solvedLimit.value t)))
  /-- Every positive field on the flag and room of the prepared field pulls
  back, by the inverse alone, to a positive field on the flag and the whole
  room of the coordinate field, with the limiting germ at the limiting solved
  branch (the inverse-coordinate pullback from which `center_pullback` and
  `coordinate_pullback` are composed; ambient formulas of the prepared field,
  such as jets in the solved direction, are read on the coordinate chart);
  prepared formal support is kept.
  Source: `04-calculus.tex:663–694,943–1105,1089–1144`;
  `05-elimination.tex:233–242,255–260,719–748`;
  formal support: `04-calculus.tex:175–181,245–289,623–648,1018–1075,1091–1105`.
  The selected scalar also retains the finite implicit substitution and
  recursive sources of its original scalar and equations.
  Source: `04-calculus.tex:1068–1105`; `05-elimination.tex:264–268,310–332`. -/
  inverse_pullback : ∀ X : RealPacketField Tag F (n + 1) 0, X.Positive →
    SamePacketFlag prepared X → prepared.core.realDomain ⊆ X.core.realDomain →
    ∀ hlimit : OrdinaryPacketLimit X,
      ∃ c : RealPacketField CoordinateTag F (n + 1) 0,
        c.Positive ∧ SamePacketFlag coordinate c ∧
          coordinate.core.realDomain ⊆ c.core.realDomain ∧
          (∀ x ∈ coordinate.core.realDomain, c.value x = X.value (inverse.map x)) ∧
          (∀ sign (ν : Retest.FlagExponent m),
            (∀ μ, μ < ν → (X.core.tree.array sign).coeff μ = 0) →
              ∀ μ, μ < ν → (c.core.tree.array sign).coeff μ = 0) ∧
          Nonempty (Hilbert16.RetestCompatibility.SourceFieldRecipe prepared →
            Hilbert16.RetestCompatibility.SourceFieldRecipe derivative →
            Hilbert16.RetestCompatibility.SourceFieldRecipe X →
            Hilbert16.RetestCompatibility.SourceFieldRecipe c) ∧
          ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun t =>
            hlimit.value (Function.update t (Fin.last n) (solvedLimit.value t))
