import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.BackgroundVariation
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RealScaleVariation
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.VariationHeights
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.FreeBackgroundCut
/-! # Saturation under exact changes of bounded backgrounds -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.FlagSequences Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Reevaluating the same free values preserves saturation, including
the logarithmic cut at every dependent/free pair in a height class. -/
theorem same_free_saturated (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l))
    (hS : Saturated S) : Saturated T := by
  refine ⟨same_free_heightSeparated S T hfree hS.1, ?_⟩
  intro i j hi hj hclass
  have hclassS := (same_free_sameHeight_iff S T hfree i j).mpr hclass
  have hij := (hS.2 i j hi hj hclassS).1
  refine ⟨hij, ?_⟩
  obtain ⟨M, hM, hbox⟩ := flag_background_box T
  let V := packetBackgroundVariation S
  let tail : BackgroundTail V M i := {
    divergent := fun l _ => (background_uniform_hierarchy S V hS M hM l).1
    separated := fun l r _ hlr => (background_uniform_hierarchy S V hS M hM l).2 r hlr }
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hnum := tail_free_log_negligible S V hS M i hi tail
    first hafter hbefore j hj hij
  have hden := tail_dependent_log_limit V M i hi tail first hafter hbefore
  have hratio := hnum.div hden hpositive.ne'
  have ht : Tendsto (fun q => (q, T.background q)) atTop
      (backgroundVariationFilter m M) :=
    tendsto_id.prodMk (tendsto_principal.mpr hbox)
  have hzero : Tendsto (fun t : ℕ × Space m =>
      Real.log (V.scale t.1 t.2 j) / Real.log (V.scale t.1 t.2 i))
      (backgroundVariationFilter m M) (𝓝 0) := by
    change Tendsto (fun t : ℕ × Space m =>
      (Real.log (V.scale t.1 t.2 j) / V.scale t.1 t.2 first) /
        (Real.log (V.scale t.1 t.2 i) / V.scale t.1 t.2 first))
      _ (𝓝 (0 / F.coefficient i first)) at hratio
    simpa only [div_div_div_cancel_right₀ (V.positive _ _ first).ne', zero_div] using hratio
  have heq (q : ℕ) := variation_eq_of_same_free S T hfree q
  simpa only [Function.comp_def, V, heq] using hzero.comp ht

variable {Tag : Type} {n : ℕ} {b : Space n}

/-- Actual real scales and backgrounds form a flag once convergence of
the selected backgrounds is supplied. -/
def fixedFreeRealFlag (C : PacketCore Tag F n b) (S : FlagSequence F)
    (hS : Saturated S) (x : ℕ → Space (n + k))
    (hx : ∀ q, x q ∈ C.realDomain)
    (hfree : ∀ q l, x q (Fin.natAdd n l) = S.scale q (F.freeNode l))
    (β : Space m)
    (hβ : Tendsto (fun q => C.realBackgroundFunction (x q)) atTop (𝓝 β)) :
    FlagSequence F where
  scale q := C.realScaleFunction (x q)
  positive q := realScaleFunction_positive C (hx q)
  diverges := (fixed_free_real_scale_hierarchy C S hS x hx hfree).1
  hierarchy := (fixed_free_real_scale_hierarchy C S hS x hx hfree).2
  background q := C.realBackgroundFunction (x q)
  backgroundLimit := β
  background_converges := hβ
  exact_dependency q := realScaleFunction_dependent C (hx q)

/-- The actual changed-point flag retains the original saturation
certificate through exact triangular reevaluation. -/
theorem fixedFreeRealFlag_saturated (C : PacketCore Tag F n b) (S : FlagSequence F)
    (hS : Saturated S) (x : ℕ → Space (n + k))
    (hx : ∀ q, x q ∈ C.realDomain)
    (hfree : ∀ q l, x q (Fin.natAdd n l) = S.scale q (F.freeNode l))
    (β : Space m)
    (hβ : Tendsto (fun q => C.realBackgroundFunction (x q)) atTop (𝓝 β)) :
    Saturated (fixedFreeRealFlag C S hS x hx hfree β hβ) := by
  apply same_free_saturated S _ ?_ hS
  intro q l
  exact ((realScaleFunction_free C (hx q) l).trans (hfree q l)).symm

end Hilbert16.AnalyticOperations
