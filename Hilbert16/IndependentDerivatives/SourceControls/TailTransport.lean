import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.Pending.FringeTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.PacketTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
/-! # Actual root-tail transport and source-preserving fringe construction

Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual packet root tail has factor one, chosen before every family.
Its full bounds and the original-relative certificate use one literal source
constructor, retaining the stored precision, reserve and numerical losses. -/
theorem packetTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) :
    TailFactorTransport (packetTailCoreOfBase C D hm) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  exact ⟨packetTailBoundsOfBase hW A E B, (packetTailBounds_factor_output hW A E B).1⟩

/-- Restrict the very bounds returned by the stronger input supplier. The
factor is evaluated at the actual fringe demand before choosing the family. -/
theorem fringeTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ) (hT : TailFactorTransport T theta) :
    TailFactorTransport (fringeTailCoreOf hm T)
      (fun R => theta (fringeTailSourceRequest T.atlas R)) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB⟩ := hT (fringeTailSourceRequest T.atlas R) (rootTailRequest hm _)
    (fringeTailSourceRequest_guarded T.atlas hG) W hW ι A E B K hK hside
  let hl := (fringeTailSourceRequest_refines hm T.atlas R).1
  have hu : ∀ u ∈ (tailRequested (⟨0, hm⟩ : Fin m) 0 R).domainUses,
      u ∈ (tailRequested ⟨0, hm⟩ 0 (fringeTailSourceRequest T.atlas R)).domainUses := by
    intro u h
    change u ∈ R.domainUses at h
    exact List.mem_append_left _ h
  exact ⟨fringeTailBoundsRestrict hl hu le_rfl (fun _ h => h) (fun _ h => h) TB,
    (fringeTailBoundsRestrict_factor_output (S' := tailRequested ⟨0, hm⟩ 0 R)
      hl hu le_rfl (fun _ h => h) (fun _ h => h) TB hTB).1⟩

/-- The same restricted bounds retain the factor and their source truncations.
No second truncation witness is selected. -/
theorem fringeTail_truncatedFactorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (theta : PacketRequest m n k b → ℝ)
    (hT : SourceTruncatedTailFactorTransport T theta) :
    SourceTruncatedTailFactorTransport (fringeTailCoreOf hm T)
      (fun R => theta (fringeTailSourceRequest T.atlas R)) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB, htr⟩ := hT (fringeTailSourceRequest T.atlas R) (rootTailRequest hm _)
    (fringeTailSourceRequest_guarded T.atlas hG) W hW ι A E B K hK hside
  let hl := (fringeTailSourceRequest_refines hm T.atlas R).1
  have hu : ∀ u ∈ (tailRequested (⟨0, hm⟩ : Fin m) 0 R).domainUses,
      u ∈ (tailRequested ⟨0, hm⟩ 0 (fringeTailSourceRequest T.atlas R)).domainUses := by
    intro u h
    change u ∈ R.domainUses at h
    exact List.mem_append_left _ h
  refine ⟨fringeTailBoundsRestrict hl hu le_rfl (fun _ h => h) (fun _ h => h) TB,
    (fringeTailBoundsRestrict_factor_output (S' := tailRequested ⟨0, hm⟩ 0 R)
      hl hu le_rfl (fun _ h => h) (fun _ h => h) TB hTB).1, ?_⟩
  exact htr

/-- Build the literal fringe companion with its domain coverage and a single
supplier retaining both source factors and canonical truncations. -/
theorem fringeTail_with_source_controls {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (theta : PacketRequest m n k b → ℝ)
    (hT : SourceTruncatedTailFactorTransport T theta) :
    ∃ T' : PacketTailCore C D ⟨0, hm⟩ 0 g,
      T'.atlas = T.atlas ∧ FringeCovered hm T' ∧
        SourceTruncatedTailFactorTransport T'
          (fun R => theta (fringeTailSourceRequest T.atlas R)) := by
  have hsrc : T.SourceTruncated := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨TB, _, htr⟩ := hT R hR hG W hW ι A E B K hK hside
    exact ⟨TB, htr⟩
  exact ⟨fringeTailCoreOf hm T, rfl, (fringeTailCoreOf_spec hm T hsrc).2,
    fringeTail_truncatedFactorTransport hm T theta hT⟩

end Hilbert16.IndependentDerivatives
