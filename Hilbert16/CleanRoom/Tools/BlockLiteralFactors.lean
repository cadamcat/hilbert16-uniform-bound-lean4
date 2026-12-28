import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.FlagSequences.ExponentTransport
/-! # The literal factors of a retested block

A retest pairs every old operation with a new one under comparisons
which embed the scalar names by the same ordered map. Hence after the
front of the retest the literal factors of the new operations are the
zero extensions of the old ones, operation by operation and for every
continuation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- After the front of a retest, every new operation carries the zero
extensions of the literal factors of its old operation. -/
theorem Retention.embedded_literal_pairs {Z W : Endpoint source} (r : Retention Z W) {t : ℕ → ℕ}
    {skip : ℕ} (emb : List.Forall₂ (r.EmbeddedStepPlain t) Z.path (W.path.drop skip)) :
    List.Forall₂ (fun i j => j.literalExponents W.m = (i.literalExponents Z.m).map (extendScaleCoefficient r.node))
      Z.instructions (W.instructions.drop skip) := by
  rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,
    List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨emb.length_eq,?_⟩
  intro a ha hb
  obtain ⟨g,s,_,ins,step,_⟩ := (List.forall₂_iff_get.mp emb).2 a ha hb
  have hu : Z.path.get ⟨a,ha⟩ ∈ Z.path := List.get_mem _ _
  have hv : (W.path.drop skip).get ⟨a,hb⟩ ∈ W.path := List.mem_of_mem_drop (List.get_mem _ _)
  have oldArity := (Z.before_earlier hu).current.choose.symm
  have newArity := (W.before_earlier hv).current.choose.symm
  exact step.literals_cast oldArity newArity r.node ins.1

/-- The literal factors of the continuation of a retest after the
front are the zero extensions of those of the old continuation. -/
theorem Retention.embedded_literal_suffix {Z W : Endpoint source} (r : Retention Z W) {t : ℕ → ℕ}
    {skip : ℕ} (emb : List.Forall₂ (r.EmbeddedStepPlain t) Z.path (W.path.drop skip)) (n₀ : ℕ) :
    (W.instructions.drop (n₀ + skip)).flatMap (Instruction.literalExponents W.m) =
      ((Z.instructions.drop n₀).flatMap (Instruction.literalExponents Z.m)).map (extendScaleCoefficient r.node) := by
  have pairs := List.forall₂_drop n₀ (r.embedded_literal_pairs emb)
  rw [List.drop_drop,Nat.add_comm skip n₀] at pairs
  exact literal_pairs_flatMap r.node pairs

/-- Literal factors read at equal scalar counts agree under the same
embedding of the scalar names. -/
theorem literal_flatMap_congr {M₁ M₂ N₁ N₂ : ℕ} (hM : M₁ = M₂) (hN : N₁ = N₂)
    {e : Fin M₂ ↪o Fin N₂} {e' : Fin M₁ ↪o Fin N₁} (he : HEq e e') (is js : List Instruction)
    (h : js.flatMap (Instruction.literalExponents N₂) =
      (is.flatMap (Instruction.literalExponents M₂)).map (extendScaleCoefficient e)) :
    js.flatMap (Instruction.literalExponents N₁) =
      (is.flatMap (Instruction.literalExponents M₁)).map (extendScaleCoefficient e') := by
  subst hM hN
  obtain rfl := eq_of_heq he
  exact h

/-- The zero extension along the identity embedding is the identity. -/
theorem extendScaleCoefficient_refl {M : ℕ} (c : Space M) :
    extendScaleCoefficient (OrderIso.refl (Fin M)).toOrderEmbedding c = c := by
  funext j
  exact extendScaleCoefficient_old (OrderIso.refl (Fin M)).toOrderEmbedding c j

/-- Zero extensions compose along composed embeddings. -/
theorem extendScaleCoefficient_comp {a b c : ℕ} (e₁ : Fin a ↪o Fin b) (e₂ : Fin b ↪o Fin c)
    (e : Fin a ↪o Fin c) (he : ∀ v, e v = e₂ (e₁ v)) (γ : Space a) :
    extendScaleCoefficient e γ = extendScaleCoefficient e₂ (extendScaleCoefficient e₁ γ) := by
  funext j
  by_cases h₂ : j ∈ Set.range e₂
  · obtain ⟨k,rfl⟩ := h₂
    rw [extendScaleCoefficient_old e₂]
    by_cases h₁ : k ∈ Set.range e₁
    · obtain ⟨i,rfl⟩ := h₁
      rw [extendScaleCoefficient_old e₁,← he,extendScaleCoefficient_old e]
    · rw [extendScaleCoefficient_new e₁ γ k h₁,extendScaleCoefficient_new e γ (e₂ k)]
      rintro ⟨i,hi⟩
      rw [he] at hi
      exact h₁ ⟨i,e₂.injective hi⟩
  · rw [extendScaleCoefficient_new e₂ _ j h₂,extendScaleCoefficient_new e γ j]
    rintro ⟨i,hi⟩
    rw [he] at hi
    exact h₂ ⟨e₁ i,hi⟩

#print axioms literal_flatMap_congr
#print axioms extendScaleCoefficient_refl
#print axioms extendScaleCoefficient_comp
#print axioms Retention.embedded_literal_pairs
#print axioms Retention.embedded_literal_suffix

end Hilbert16.CleanRoom
