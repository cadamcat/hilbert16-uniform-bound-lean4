import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Openness of the logarithm domains
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Intersection of `{x | complexOrdinaryPart x ∈ E.domain}` (preimage of an open set under a continuous linear projection) with `flagFreeLogDomain t`. For `none`: finite intersection of preimages of `Complex.slitPlane` (`Complex.isOpen_slitPlane`). For `some P`: use `IsOpen` of `{x | x_s ∈ slitPlane}`, then `ContinuousOn.isOpen_inter_preimage` successively: `Complex.log` is continuous on the slit plane (`continuousAt_clog`), `P.freeLog` is continuous on the open `P.domain` (`P.freeLog_analytic.continuousOn`), exponential and division by a nonzero exponential are continuous. -/
private theorem isOpen_flagFreeLogDomain (t : FlagLift F) :
    IsOpen (flagFreeLogDomain (n := n) t) := by
  cases t with
  | none =>
      have hset : flagFreeLogDomain (m := m) (n := n) (F := F) none = ⋂ l : Fin k,
          {x : ComplexSpace (n + k) | x (Fin.natAdd n l) ∈ Complex.slitPlane} := by
        ext x
        simp [flagFreeLogDomain]
      rw [hset]
      exact isOpen_iInter_of_finite fun l =>
        Complex.isOpen_slitPlane.preimage (continuous_apply (Fin.natAdd n l))
  | some P =>
      let ix : Fin (n + k) := Fin.natAdd n (pathSmallestFree P)
      let s0 : Set (ComplexSpace (n + k)) :=
        {x | x ix ∈ Complex.slitPlane}
      let s1 : Set (ComplexSpace (n + k)) :=
        s0 ∩ {x | Complex.log (x ix) ∈ Complex.slitPlane}
      let s2 : Set (ComplexSpace (n + k)) :=
        s1 ∩ {x | pathSlowCoordinate P x ∈ P.domain}
      have hclog : ContinuousOn Complex.log Complex.slitPlane := by
        intro z hz
        exact (continuousAt_clog hz).continuousWithinAt
      have hs0 : IsOpen s0 := by
        exact Complex.isOpen_slitPlane.preimage
          (continuous_apply ix)
      have hlog : ContinuousOn
          (fun x : ComplexSpace (n + k) =>
            Complex.log (x ix)) s0 :=
        hclog.comp (continuous_apply ix).continuousOn (by intro x hx; exact hx)
      have hs1 : IsOpen s1 := by
        exact hlog.isOpen_inter_preimage hs0 Complex.isOpen_slitPlane
      have hslow : ContinuousOn (pathSlowCoordinate P) s1 := by
        exact hclog.comp (hlog.mono (by intro x hx; exact hx.1))
          (by intro x hx; exact hx.2)
      have hs2 : IsOpen s2 := by
        exact hslow.isOpen_inter_preimage hs1 P.domain_open
      have hfree : ContinuousOn
          (fun x : ComplexSpace (n + k) => P.freeLog (pathSlowCoordinate P x)) s2 :=
        P.freeLog_analytic.continuousOn.comp
          (hslow.mono (by intro x hx; exact hx.1))
          (by intro x hx; exact hx.2)
      have hratio : ∀ l : Fin k, ContinuousOn
          (fun x : ComplexSpace (n + k) =>
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l)) s2 := by
        intro l
        have hnum : ContinuousOn (fun x : ComplexSpace (n + k) => x (Fin.natAdd n l)) s2 :=
          (continuous_apply (Fin.natAdd n l)).continuousOn
        have hfreeCoord : ContinuousOn
            (fun x : ComplexSpace (n + k) => P.freeLog (pathSlowCoordinate P x) l) s2 :=
          (continuous_apply l).continuousOn.comp hfree
            (by intro x hx; exact Set.mem_univ _)
        have hexp : ContinuousOn
            (fun x : ComplexSpace (n + k) =>
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l)) s2 :=
          Complex.continuous_exp.continuousOn.comp hfreeCoord
            (by intro x hx; exact Set.mem_univ _)
        exact hnum.div hexp (by intro x hx; exact Complex.exp_ne_zero _)
      have hratioOpen : ∀ l : Fin k, IsOpen
          (s2 ∩ {x : ComplexSpace (n + k) |
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈ Complex.slitPlane}) := by
        intro l
        exact (hratio l).isOpen_inter_preimage hs2 Complex.isOpen_slitPlane
      have hratioAll : IsOpen (⋂ l : Fin k,
          (s2 ∩ {x : ComplexSpace (n + k) |
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈ Complex.slitPlane})) :=
        isOpen_iInter_of_finite hratioOpen
      have hset : flagFreeLogDomain (m := m) (n := n) (F := F) (some P) =
          s2 ∩ ⋂ l : Fin k, {x : ComplexSpace (n + k) |
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈ Complex.slitPlane} := by
        ext x
        simp only [flagFreeLogDomain, s0, s1, s2, ix, pathSlowCoordinate,
          Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hA, hB, hC, hD⟩
          exact ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
        · rintro ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
          exact ⟨hA, hB, hC, hD⟩
      rw [hset]
      have hset' : s2 ∩ ⋂ l : Fin k, {x : ComplexSpace (n + k) |
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈ Complex.slitPlane} =
          s2 ∩ ⋂ l : Fin k, (s2 ∩ {x : ComplexSpace (n + k) |
            x (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈ Complex.slitPlane}) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hx, hl⟩
          exact ⟨hx, fun l => ⟨hx, hl l⟩⟩
        · rintro ⟨hx, hl⟩
          exact ⟨hx, fun l => (hl l).2⟩
      rw [hset']
      exact hs2.inter hratioAll

/-- Each determination of the logarithms has an open domain. -/
theorem isOpen_flagLogDomain (E : FlagChartExtension C) (t : FlagLift F) :
    IsOpen (flagLogDomain (n := n) E t) := by
  have hfree := isOpen_flagFreeLogDomain (n := n) t
  have hproj : Continuous (fun x : ComplexSpace (n + k) =>
      complexOrdinaryPart (n := n) x) := by
    exact continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hOrdOpen : IsOpen
      {x : ComplexSpace (n + k) | complexOrdinaryPart (n := n) x ∈ E.domain} :=
    E.domain_open.preimage hproj
  change IsOpen (flagFreeLogDomain t ∩
    {x : ComplexSpace (n + k) | complexOrdinaryPart (n := n) x ∈ E.domain})
  exact hfree.inter hOrdOpen

end Hilbert16.OneRateLayers
