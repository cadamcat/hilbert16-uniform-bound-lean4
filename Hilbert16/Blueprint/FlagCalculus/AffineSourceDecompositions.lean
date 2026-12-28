import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.InitialSourceUnitJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CoveredSourceDomain
/-! # Empty actual source lists for coordinate and zero backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
  {C : PacketCore Tag F n (0 : Space n)} {R : PacketRequest m n k (0 : Space n)}

/-- The family coverage supplies each requested source at its occurrence.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:101–127. -/
theorem initialRequestedSourceDomain (P : InitialSourcePlan C R)
    {T : PacketTest F n (0 : Space n) P.working} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (a : PacketAtom C)
    (requested : RequestedSourceObject P.working sign j a)
    (H : RateThreshold m)
    (cover : ∀ z, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    T.sourceRegion H sign j a ⊆ a.domain E :=
  (requestedSource_open_domain E requested cover).2

/-- Every actual requested coordinate or zero-background source has zero
independent/path defect. The original open source domain supplies path
holomorphy; no Taylor-error differentiation is used.
Source: 04-calculus.tex:95–127,141–158. -/
theorem initialAffineSourceDefect_zero (P : InitialSourcePlan C R) (i₀ : Fin n)
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n 0 0)
    {T : PacketTest F n (0 : Space n) P.working} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (a : PacketAtom C)
    (requested : RequestedSourceObject P.working sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (hd : z ∈ a.domain E) :
    liftedDefect (a.evaluation E) word direction z = 0 := by
  classical
  rcases requested with ⟨α, rfl, hlabel⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hlabel⟩
  · by_cases hα : α = 0
    · have literal : ∀ r x, x ∈ (C.raw sign ⟨j.castSucc, α⟩).domain r →
          (C.raw sign ⟨j.castSucc, α⟩).value r x = x (Fin.castAdd k i₀) := by
        intro r x hx
        simpa only [ite_eq_left hα] using actual sign ⟨j.castSucc, α⟩ r x hx
      have analytic : AnalyticAt ℂ (fun w => T.input w (Fin.castAdd k i₀)) z := by
        have h := ((ContinuousLinearMap.proj i₀ : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
          (T.ordinary.holomorphic z (T.room_ordinary_range hz).1)
        have hinst : (RCLike.innerProductSpace.toNormedSpace : NormedSpace ℂ ℂ) =
            NormedField.toNormedSpace := by
          ext a b
          rfl
        rw [← hinst] at h
        simpa only [PacketTest.input, Fin.append_left, Function.comp_def,
          ContinuousLinearMap.proj_apply] using h
      exact (E.raw sign ⟨j.castSucc, α⟩).coordinateSourceDefect_zero (Fin.castAdd k i₀)
        literal _ (E.domain_open sign _) Subset.rfl hd analytic word direction
    · have literal : ∀ r x, x ∈ (C.raw sign ⟨j.castSucc, α⟩).domain r →
          (C.raw sign ⟨j.castSucc, α⟩).value r x = 0 := by
        intro r x hx
        simpa only [ite_eq_right hα] using actual sign ⟨j.castSucc, α⟩ r x hx
      exact (E.raw sign ⟨j.castSucc, α⟩).zeroSourceDefect_zero literal _
        (E.domain_open sign _) Subset.rfl hd word direction
  · exact (E.background sign j l).zeroSourceDefect_zero (zeroBackgroundSourceValues zero sign j l)
      _ (T.geometry.room sign j).isOpen_domain Subset.rfl hz word direction
  · have literal : ∀ r x, x ∈ ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r →
        ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x = 0 := by
      change ∀ r x, x ∈ ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, α⟩).domain r →
        ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, α⟩).value r x = 0
      rw [zero l]
      intros
      rfl
    exact (E.backgroundRaw l sign ⟨j.castSucc, α⟩).zeroSourceDefect_zero literal _
      (E.backgroundRawDomain_open l sign _) Subset.rfl hd word direction

/-- The actual uniform source list is empty. Its count is definitionally
zero, so supported precision losses introduce no hidden nonzero terms.
Source: 03-separation.tex:174–205; 04-calculus.tex:95–127. -/
def affineSourceDecomposition (P : InitialSourcePlan C R) (i₀ : Fin n)
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n 0 0)
    {T : PacketTest F n (0 : Space n) P.working} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (a : PacketAtom C)
    (requested : RequestedSourceObject P.working sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m)
    (cover : ∀ z, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    SourceDecomposition E sign j a word direction H :=
  let within := initialRequestedSourceDomain P E sign j a requested H cover
  sourceDecompositionOfZeroOn E sign j a word direction H within
    (fun _ hz => initialAffineSourceDefect_zero P i₀ actual zero E sign j a requested word direction
      hz.1.1.1 (within hz))

#print axioms initialRequestedSourceDomain
#print axioms initialAffineSourceDefect_zero
#print axioms affineSourceDecomposition

end Hilbert16.Blueprint
