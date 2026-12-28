import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
/-!
# Exact background expansion of the triangular logarithm defects

Resolve each dependent logarithm through later scales. The resulting finite
weights multiply the actual current background sources on the same band.
Source: 03-separation.tex:174–205,270–294,379–411; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The defect of the actual current background is its supported source sum below the side
of the band and in the forward window. Source: 03-separation.tex:91–147,174–205. -/
theorem band_background_defect_eq_sources_from_bounds
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {hzeroth : [] ∈ R.derivatives}
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hwin : (A.test i).InWindow B.threshold z.re) :
    pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z =
      ∑ q, ((B.sources i sign j (.background sign j r)
        (Or.inr (Or.inl ⟨r, rfl⟩)) [] hzeroth .path).source q).value z := by
  let S := B.sources i sign j (.background sign j r)
    (Or.inr (Or.inl ⟨r, rfl⟩)) [] hzeroth .path
  have hlocal : (fun w => ((A.test i).geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [bandRoom_domain_isOpen ((A.test i).geometry.room sign j) |>.mem_nhds hz.1]
      with w hw
    exact ((E i).background_identity sign j r w hw).symm
  rw [pathDefect_congr hlocal]
  exact S.exact_sum z ⟨⟨hz, hwin⟩, trivial⟩

def logDefectWeight {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    : Fin m → Fin m → ℂ → ℂ
  | r, l, z =>
      if hfree : r ∈ Set.range F.freeNode then 0 else
        (if r = l then 1 else 0) +
          ∑ a : Fin m,
            if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                logDefectWeight geometry sign j a l z
            else 0
termination_by r l z => m - r.val
decreasing_by
  all_goals simp_wf
  omega

theorem sum_if_eq_filter {α : Type} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℂ) :
    (∑ a, if h : p a then f a else 0) =
      ∑ a ∈ Finset.univ.filter p, f a := by
  classical
  simp [Finset.sum_filter]

theorem logDefectWeight_background_expansion {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (r : Fin m) :
    pathDefect ((T.geometry.determination sign j).logarithm r) z =
      ∑ l : Fin m, logDefectWeight T.geometry sign j r l z *
        pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
  classical
  have haux : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d →
      pathDefect ((T.geometry.determination sign j).logarithm r) z =
        ∑ l : Fin m, logDefectWeight T.geometry sign j r l z *
          pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hmeasure
      by_cases hfree : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfree
        rw [band_free_logarithm_defect T.geometry hz t]
        simp [logDefectWeight]
      · rw [band_dependent_logarithm_defect T.geometry hz hfree]
        have hcoeff (a : Fin m) : ¬ r.val < a.val → F.coefficient r a = 0 := by
          intro ha
          apply F.triangular
          exact Fin.le_iff_val_le_val.mpr (by omega)
        have hreplace :
            (∑ a : Fin m, (F.coefficient r a : ℂ) *
                (T.geometry.determination sign j).scale a z *
                pathDefect ((T.geometry.determination sign j).logarithm a) z) =
              ∑ a : Fin m, (if h : r.val < a.val then
                (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                  pathDefect ((T.geometry.determination sign j).logarithm a) z else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases h : r.val < a.val
          · simp [h]
          · simp [h, hcoeff a h]
        rw [hreplace]
        have hDA : ∀ a : Fin m, r.val < a.val →
            pathDefect ((T.geometry.determination sign j).logarithm a) z =
              ∑ l : Fin m, logDefectWeight T.geometry sign j a l z *
                pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
          intro a ha
          have hlt : m - a.val < d := by omega
          exact ih (m - a.val) hlt a rfl
        have hreplace₂ :
            (∑ a : Fin m, (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                pathDefect ((T.geometry.determination sign j).logarithm a) z else 0)) =
              ∑ a : Fin m, (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                (∑ l : Fin m, logDefectWeight T.geometry sign j a l z *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z)
                else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases h : r.val < a.val
          · rw [hDA a h]
          · simp [h]
        rw [hreplace₂]
        let S : Finset (Fin m) := Finset.univ.filter (fun a => r.val < a.val)
        have hdouble :
            (∑ a : Fin m, (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                (∑ l : Fin m, logDefectWeight T.geometry sign j a l z *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z)
                else 0)) =
              ∑ l : Fin m,
                (∑ a : Fin m, (if h : r.val < a.val then
                  (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                    logDefectWeight T.geometry sign j a l z else 0)) *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
          have hleft := sum_if_eq_filter (fun a : Fin m => r.val < a.val)
            (fun a => (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
              (∑ l : Fin m, logDefectWeight T.geometry sign j a l z *
                pathDefect (fun w => (T.geometry.determination sign j).background w l) z))
          rw [hleft]
          calc
            _ = ∑ a ∈ S, ∑ l : Fin m,
                ((F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                  logDefectWeight T.geometry sign j a l z) *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l hl
              ring
            _ = ∑ l : Fin m, ∑ a ∈ S,
                ((F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                  logDefectWeight T.geometry sign j a l z) *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
              rw [Finset.sum_comm]
            _ = ∑ l : Fin m,
                (∑ a ∈ S, (F.coefficient r a : ℂ) *
                  (T.geometry.determination sign j).scale a z *
                    logDefectWeight T.geometry sign j a l z) *
                  pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [Finset.sum_mul]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro l hl
              have hsum := sum_if_eq_filter (fun a : Fin m => r.val < a.val)
                (fun a => (F.coefficient r a : ℂ) *
                  (T.geometry.determination sign j).scale a z *
                    logDefectWeight T.geometry sign j a l z)
              have hsum' :
                  (∑ a ∈ S, (F.coefficient r a : ℂ) *
                    (T.geometry.determination sign j).scale a z *
                      logDefectWeight T.geometry sign j a l z) =
                    ∑ a : Fin m, (if h : r.val < a.val then
                      (F.coefficient r a : ℂ) * (T.geometry.determination sign j).scale a z *
                        logDefectWeight T.geometry sign j a l z else 0) := by
                simpa [S] using hsum.symm
              exact congrArg (fun x : ℂ => x *
                pathDefect (fun w => (T.geometry.determination sign j).background w l) z) hsum'
        have hbg : pathDefect (fun w =>
            (T.geometry.determination sign j).background w r) z =
              ∑ l : Fin m, (if r = l then (1 : ℂ) else 0) *
                pathDefect (fun w => (T.geometry.determination sign j).background w l) z := by
          simp
        rw [hdouble, hbg]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        rw [logDefectWeight]
        simp [hfree]
        by_cases hrl : r = l
        · subst l
          simp
          ring
        · simp [hrl]
  exact haux (m - r.val) r rfl


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
