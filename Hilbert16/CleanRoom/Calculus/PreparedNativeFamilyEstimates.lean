import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedNativeComplexJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealInputs
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedStageGlobalPaths
/-! # The uniform estimates of an actual selected native family -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- From the original controlled tests and free paths which follow the rules down to a column, with the comparison of
the column readable after the start, produce the estimates of each actual native determination. The strip path may
start at its strip; at each point after the start the rules move their column to that point, where the native jets read
them. The common numerical threshold, constants and error moduli are chosen before the test member, its ordinary
interpolant or its angular start.
Source: `02-flags.tex:286–404,426–552,793–835`; `04-calculus.tex:46–77,751–812`. -/
theorem controlledFamily_rulesToPathEstimates (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M width : ℝ} (hM : 0 < M) (widthPositive : 0 < width)
    (N : ℕ) :
    ∃ (H : RateThreshold m) (clock K : ℝ) (power : ℕ)
      (error : VanishingModulus) (exceptionalError : ℕ → VanishingModulus),
      CommonFar A H ∧ 0 < K ∧
      ∀ a (Q : FreePath F) (D : BandDetermination Q) (start : ℝ),
        Q.freeLog = (A.test a).path.freeLog → Q.start = (A.test a).path.start →
        Q.anchor = (A.test a).path.anchor → Q.uncappedAnchor = (A.test a).path.uncappedAnchor →
        (∀ l, Q.referenceLog (F.freeNode l) = (A.test a).path.referenceLog (F.freeNode l)) →
        Q.domain = univ → D.domain = interpolationStrip width →
        (∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain) →
        (∀ u : ℝ, ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (Q.referenceBackground t i : ℂ)) →
        (∀ t i, |Q.referenceBackground t i| ≤ M ∧ |deriv (fun u => Q.referenceBackground u i) t| ≤ M) →
        (∀ z ∈ D.domain, ∀ i, ‖D.background z i‖ ≤ M) →
        ∀ (S : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
          (∀ l, GlobalFreeNodeRule S q Q B η l) → (∀ l, η l ≤ 1) →
          (∀ i, i ∉ range F.freeNode → Q.uncappedAnchor i = none) →
          (∀ (l : Fin k) (u : ℝ), Q.start < u → Q.anchor - B ≤ u →
            Q.referenceLog (F.freeNode l) (Q.anchor - B) ≤ Q.referenceLog (F.freeNode l) u) →
          Q.start ≤ start → Q.anchor - B ≤ start →
          clock ≤ start → (A.test a).workingAnchor - R.backstep ≤ start →
          (∀ u, start < u → H.Ready (A.test a).path u) →
          ∃ T : PathEstimates Q (fun _ _ => D) N 4 start,
            T.constant = K ∧ T.polylogPower = power ∧ T.error = error ∧ T.exceptional_error = exceptionalError := by
  obtain ⟨floor, Kjet, Kfree, jetPower, floorOne, KjetPositive, KfreePositive, jets⟩ :=
    nativeComplexJets F (M := M) widthPositive (max N 2)
  obtain ⟨H, Kreal, realPower, Eexceptional, common, KrealPositive, real⟩ :=
    controlledFamily_preparedNativeRealInputs anchors A hM widthPositive floor
  obtain ⟨clock, assemble⟩ := nativePathEstimates_of_jetBounds F N jetPower realPower widthPositive
    KrealPositive KjetPositive (Kfree := Kfree)
  let K := max Kreal (max Kjet Kfree)
  let power := max realPower jetPower
  let error := nativeAngularError Kjet KjetPositive.le
  refine ⟨H, clock, K, power, error, Eexceptional, common, KrealPositive.trans_le (le_max_left _ _), ?_⟩
  intro a Q D start free oldStart oldAnchor oldMark oldReal whole domain background realBackground bounded complexBound S
    q B η Qglobal small Qdependent low Qstarts forward clockReady late ready
  let old := A.test a
  let P := FreePath.withReferenceBackground old.path Q.referenceBackground Q.referenceBackground_smooth
  have Pfree : P.freeLog = Q.freeLog := free.symm
  have Pbackground : P.referenceBackground = Q.referenceBackground := rfl
  have Pstart : P.start = Q.start := oldStart.symm
  have Panchor : P.anchor = Q.anchor := oldAnchor.symm
  have Pmark : P.uncappedAnchor = Q.uncappedAnchor := oldMark.symm
  have Pglobal (l : Fin k) : GlobalFreeNodeRule S q P B η l :=
    GlobalFreeNodeRule.of_same_free Pfree Panchor (fun r => congrFun Pmark _)
      (fun r => (FreePath.withReferenceBackground_log_eq old.path Q.referenceBackground Q.referenceBackground_smooth
        (Set.mem_range_self r)).trans (oldReal r).symm) (Qglobal l)
  have Pdependent (i : Fin m) (dependent : i ∉ range F.freeNode) : P.uncappedAnchor i = none := by
    rw [Pmark]
    exact Qdependent i dependent
  have Pforward : P.anchor - B ≤ start := by rw [Panchor]; exact forward
  have Pstarts : P.start ≤ start := Pstart.symm ▸ Qstarts
  obtain ⟨reals, measured⟩ := real a Q.referenceBackground Q.referenceBackground_smooth bounded S q B
    η Pglobal small Pdependent start late ready
  have Qreals := PreparedNativeRealBounds.transfer reals Pstarts Qstarts Pfree Pbackground Panchor Pmark
  refine assemble Q D start Eexceptional clockReady Qstarts whole domain background realBackground Qreals ?_
  intro u band v past height z hit r rOrder
  have Qpast := Qstarts.trans_lt past
  have Ppast := Pstarts.trans_lt past
  have same (i : Fin m) := FreePath.native_log_rate_eq P Q Pfree Pbackground Ppast Qpast i
  have log (i : Fin m) := (same i).1
  have rate (i : Fin m) := (same i).2
  obtain ⟨initial, gap, leading, adjacent⟩ := measured u past
  have Qinitial (i : Fin m) : floor ≤ Q.referenceLog i u := by rw [← log i]; exact initial i
  have Qgap (i j : Fin m) (ord : i < j) : floor ≤ Q.referenceLog i u - Q.referenceLog j u := by
    rw [← log i, ← log j]
    exact gap i j ord
  have scale (c : Fin m) : P.scale c u = Q.scale c u := congrArg Real.exp (log c)
  have Qleading (i c : Fin m) (child : LeadingChild F i c) :
      F.coefficient i c * Q.scale c u / 4 ≤ Q.referenceLog i u := by
    rw [← scale c, ← log i]
    exact leading i c child
  have Qadjacent (i j : Fin m) (step : j.val = i.val + 1) : PreparedAdjacentGapScale Q i j u := by
    have read : PreparedAdjacentGapScale P i j u := adjacent i j step
    rcases read with free | comparable | ⟨depI, depJ, c, after, positive, removed, bound⟩
    · exact Or.inl free
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [← log i, ← log j]
        exact comparable.1
      · rw [← log i, ← log j]
        exact comparable.2
    · refine Or.inr (Or.inr ⟨depI, depJ, c, after, positive, removed, ?_⟩)
      rw [← scale c, ← log i, ← log j]
      exact bound
  have analytic (i : Fin m) := BandDetermination.analytic_logs_of_background D
    (by rw [whole]; exact subset_univ _) background i
  have realAt (i : Fin m) := (realBackground u).self_of_nhds i
  have moved : Q.anchor - (Q.anchor - u) = u := sub_sub_cancel _ _
  have Qraised (l : Fin k) : GlobalFreeNodeRule S q Q (Q.anchor - u) η l :=
    GlobalFreeNodeRule.raiseColumn (Qglobal l) fun c => by
      rw [moved]
      exact low c u Qpast (forward.trans past.le)
  exact jets Q D S q (Q.anchor - u) η Qraised (by rw [moved]; exact Qpast) u moved.le
    domain analytic realAt complexBound Qinitial Qgap Qleading Qadjacent band v height hit r rOrder

end Hilbert16.CleanRoom
