import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerLateralGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Approximations2

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At a point of the room of band `j` below the top of its collar (and, when
`j = L + 1`, below the top of the collar of band `L`), the level-`L` lateral
gluing is the band function `v j`, or differs from it by a cutoff multiple of
the difference with an adjacent band, across a collar that contains the point. -/
theorem innerLateralGlue_cases (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (L : Fin m) (hL : L ≤ p) (v : Fin m → ℂ → ℂ) (j : Fin m) (z : ℂ)
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (htop : signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re)
    (hjL : j.val ≤ L.val + 1)
    (hLtop : j.val = L.val + 1 → signedHeight sign z <
      ((A.test i).geometry.room sign L).good z.re +
        ((A.test i).geometry.room sign L).collarWidth z.re) :
    innerLateralGlue G i sign L hL v z = v j z ∨
    (∃ (_ : j < L) (hj : j.val + 1 < m) (χ : ℂ), ‖χ‖ ≤ 1 ∧
      z ∈ ((A.test i).geometry.room sign j).collar ∧
      innerLateralGlue G i sign L hL v z = v j z + χ * (v ⟨j.val + 1, hj⟩ z - v j z)) ∨
    (∃ (hj : 0 < j.val) (χ : ℂ), ‖χ‖ ≤ 1 ∧
      z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar ∧
      innerLateralGlue G i sign L hL v z =
        v j z + χ * (v ⟨j.val - 1, by omega⟩ z - v j z)) := by
  obtain ⟨hpiece, hcollar, -⟩ := innerLateralGlue_local G i sign L hL v
  have hrs (k : Fin m) : ((A.test i).geometry.room sign k).start < z.re := by
    rw [(A.test i).geometry.common_start]; exact hstart
  by_cases hA : ∃ h0 : 0 < j.val, signedHeight sign z ≤
      ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
        ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re
  · obtain ⟨h0, hle⟩ := hA
    let jm : Fin m := ⟨j.val - 1, by omega⟩
    have hjmj : jm < j := by change j.val - 1 < j.val; omega
    have hent : ((A.test i).geometry.room sign j).lower z.re =
        ((A.test i).geometry.room sign jm).good z.re -
          ((A.test i).geometry.room sign jm).collarWidth z.re :=
      (A.test i).geometry.entering_boundary sign j h0 z.re hstart
    have hlowj := hz.2.1
    have hsep := collar_edges_separated (A.test i).geometry sign hstart hjmj
    have hcj := ((A.test i).geometry.room sign j).collar_positive z.re (hrs j)
    rcases eq_or_lt_of_le hle with heq | hlt
    · -- on the upper edge of the previous collar: a closed pure piece
      have hjLe : j ≤ L := by
        by_contra hcon
        have hjv : j.val = L.val + 1 := by
          have := not_le.mp hcon; change L.val < j.val at this; omega
        have hLjm : L = jm := Fin.ext (by change L.val = j.val - 1; omega)
        have h1 := hLtop hjv
        rw [hLjm] at h1
        change signedHeight sign z < ((A.test i).geometry.room sign jm).good z.re +
          ((A.test i).geometry.room sign jm).collarWidth z.re at h1
        change signedHeight sign z = ((A.test i).geometry.room sign jm).good z.re +
          ((A.test i).geometry.room sign jm).collarWidth z.re at heq
        linarith
      left
      refine (hpiece j hjLe z ⟨hz, fun _ => heq.ge, fun _ => ?_⟩).eq_of_nhds
      change signedHeight sign z = ((A.test i).geometry.room sign jm).good z.re +
        ((A.test i).geometry.room sign jm).collarWidth z.re at heq
      linarith
    · -- inside the previous collar
      have hojm := ((A.test i).geometry.room sign jm).ordered z.re (hrs jm)
      have hswm := ((A.test i).geometry.room sign jm).side_positive z.re (hrs jm)
      change signedHeight sign z < ((A.test i).geometry.room sign jm).good z.re +
        ((A.test i).geometry.room sign jm).collarWidth z.re at hlt
      have hcol : z ∈ ((A.test i).geometry.room sign jm).collar := by
        refine ⟨⟨hrs jm, ?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
        · linarith [hojm.1]
        · linarith [hojm.2.1, hojm.2.2]
        · linarith
        · linarith
      by_cases hjmL : jm < L
      · right; right
        have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
        have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
        have h := (hcollar jm hjmL z hcol).eq_of_nhds
        have hnorm := (join_cutoff_norms G (lt_of_lt_of_le hjmL hL) hcol).1
        refine ⟨h0, 1 - ((G.packet i sign).joinRule jm (lt_of_lt_of_le hjmL hL)).value z,
          hnorm, hcol, ?_⟩
        rw [h]
        simp only [hidx]
        change _ = v j z + _ * (v jm z - v j z)
        ring
      · right; right
        have hLjm : L = jm := by
          apply Fin.ext
          have := not_lt.mp hjmL
          change L.val ≤ j.val - 1 at this
          omega
        have hpieceL : z ∈ coupledClosedInterior (A.test i).geometry sign L L := by
          rw [hLjm]
          refine ⟨hcol.1, fun hpos => ?_, fun hlt' => absurd hlt' (lt_irrefl _)⟩
          have hprev : (⟨jm.val - 1, by omega⟩ : Fin m) < jm := by
            change jm.val - 1 < jm.val; omega
          have hsep' := collar_edges_separated (A.test i).geometry sign hstart hprev
          linarith
        have h := (hpiece L le_rfl z hpieceL).eq_of_nhds
        refine ⟨h0, 1, by simp, hcol, ?_⟩
        rw [h, hLjm]
        change v jm z = v j z + 1 * (v jm z - v j z)
        ring
  · -- above the previous collar
    push_neg at hA
    have hjLe : j ≤ L := by
      by_contra hcon
      have hjv : j.val = L.val + 1 := by
        have := not_le.mp hcon; change L.val < j.val at this; omega
      have h0 : 0 < j.val := by omega
      have hLjm : (⟨j.val - 1, by omega⟩ : Fin m) = L := Fin.ext (by change j.val - 1 = L.val; omega)
      have h1 := hA h0
      rw [hLjm] at h1
      linarith [hLtop hjv]
    by_cases hB : j < L ∧ ((A.test i).geometry.room sign j).good z.re -
        ((A.test i).geometry.room sign j).collarWidth z.re < signedHeight sign z
    · right; left
      have hj1 : j.val + 1 < m := by
        have h1 := hB.1; change j.val < L.val at h1; have := L.isLt; omega
      have hcol : z ∈ ((A.test i).geometry.room sign j).collar :=
        ⟨hz, abs_lt.mpr ⟨by linarith [hB.2], by linarith⟩⟩
      have h := (hcollar j hB.1 z hcol).eq_of_nhds
      have hnorm := (join_cutoff_norms G (lt_of_lt_of_le hB.1 hL) hcol).2
      refine ⟨hB.1, hj1, ((G.packet i sign).joinRule j (lt_of_lt_of_le hB.1 hL)).value z,
        hnorm, hcol, ?_⟩
      rw [h]
      ring
    · left
      refine (hpiece j hjLe z ⟨hz, fun h0 => (hA h0).le, fun hjL' => ?_⟩).eq_of_nhds
      by_contra hcon
      exact hB ⟨hjL', not_le.mp hcon⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A point of the room of band `j` on the nonnegative side, below the top of
the collar of `j` (and of `L` when `j = L + 1`), lies in the root-clipped
level-`L` coupled domain of its side. -/
theorem mem_rootClipped_level {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (L j : Fin m) (z : ℂ) (hstart : geometry.commonStart < z.re)
    (hz : z ∈ (geometry.room sign j).domain) (hh : 0 ≤ signedHeight sign z)
    (htop : signedHeight sign z < (geometry.room sign j).good z.re +
      (geometry.room sign j).collarWidth z.re)
    (hjL : j.val ≤ L.val + 1)
    (hLtop : j.val = L.val + 1 → signedHeight sign z <
      (geometry.room sign L).good z.re + (geometry.room sign L).collarWidth z.re) :
    z ∈ coupledDomain (rootClippedGeometry geometry) sign L := by
  have hrs (k : Fin m) : (geometry.room sign k).start < z.re := by
    rw [geometry.common_start]; exact hstart
  have hrs' (k : Fin m) : (geometry.room (!sign) k).start < z.re := by
    rw [geometry.common_start]; exact hstart
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  rw [rootClipped_coupledDomain_eq_inter geometry (root := root) rfl sign L]
  refine ⟨?_, ?_⟩
  · by_cases hjLe : j ≤ L
    · refine ⟨j, hjLe, hz, ?_⟩
      split_ifs with hlt
      · exact htop
      · have hjeq : j = L := le_antisymm hjLe (not_lt.mp hlt)
        have ho := (geometry.room sign j).ordered z.re (hrs j)
        have hsw := (geometry.room sign j).side_positive z.re (hrs j)
        rw [← hjeq]
        linarith [ho.2.1]
    · have hjv : j.val = L.val + 1 := by
        have := not_le.mp hjLe; change L.val < j.val at this; omega
      have h0 : 0 < j.val := by omega
      have hLm : (⟨j.val - 1, by omega⟩ : Fin m) = L := Fin.ext (by change j.val - 1 = L.val; omega)
      have hent := geometry.entering_boundary sign j h0 z.re hstart
      rw [hLm] at hent
      have hoL := (geometry.room sign L).ordered z.re (hrs L)
      have hswL := (geometry.room sign L).side_positive z.re (hrs L)
      have hLt := hLtop hjv
      refine ⟨L, le_rfl, ⟨hrs L, ?_, ?_⟩, ?_⟩
      · linarith [hz.2.1, hoL.1]
      · linarith [hoL.2.1, hoL.2.2]
      · rw [if_neg (lt_irrefl L)]
        linarith [hoL.2.1]
  · have hgood := ((geometry.room (!sign) root).collar_small z.re (hrs' root)).1
    change -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z
    linarith

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
