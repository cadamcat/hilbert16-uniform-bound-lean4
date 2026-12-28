import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Common start of the coupled domain

Source: 03-separation.tex:321–433.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

/-- Positive adjacent gaps order all reference logarithms. -/
theorem antitone_referenceLog_of_adjacent (P : FreePath F) (u : ℝ)
    (h : ∀ (i : Fin m) (hi : i.val + 1 < m), P.referenceLog ⟨i.val + 1, hi⟩ u ≤ P.referenceLog i u) :
    Antitone (fun l => P.referenceLog l u) := by
  intro a b hab
  have key : ∀ n (hn : n < m), a.val ≤ n → P.referenceLog ⟨n, hn⟩ u ≤ P.referenceLog a u := by
    intro n hn han
    induction n with
    | zero =>
      have : a = ⟨0, hn⟩ := Fin.ext (by simp only; omega)
      rw [this]
    | succ n ih =>
      rcases Nat.lt_or_ge a.val (n + 1) with h' | h'
      · exact (h ⟨n, by omega⟩ hn).trans (ih (by omega) (by omega))
      · have : a = ⟨n + 1, hn⟩ := Fin.ext (by simp only; omega)
        rw [this]
  exact key b.val b.isLt hab

/-- Every point of the original coupled domain lies after the common start. -/
theorem commonStart_lt_of_coupledDomain_mem {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {p : Fin m} {z : ℂ}
    (hz : z ∈ coupledDomain geometry sign p) : geometry.commonStart < z.re := by
  obtain ⟨j, _, hband, _⟩ := hz
  simpa only [geometry.common_start] using hband.1


end Hilbert16.PackageProofs.SourceRatios
