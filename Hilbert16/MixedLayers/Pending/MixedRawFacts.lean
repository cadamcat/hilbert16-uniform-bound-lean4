import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-!
# Facts about the raw functions of a comparable mixed passage
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. Copy the proof of `layerRaw_independent` (OneRateLayers/Pending/LayerRawIndependent.lean) with `central` in
place of `layerCentral`; the root case needs `hcentral` at band `0`. -/
theorem mixedRaw_independent (central : LiftedFunction (FlagLift F) (n + k))
    (hcentral : central.IndependentBefore (fun l => (F.freeNode l).val) 0) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (hprefix : ∀ sign α, (prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val)
    (sign : Bool) (α : PacketLabel m) :
    (mixedRaw central T prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val := by
  classical
  by_cases hroot : α.1 = 0
  · have hdepth : α.1.val = 0 := congrArg Fin.val hroot
    simp only [mixedRaw, if_pos hroot]
    rw [hdepth]
    exact hcentral
  · by_cases habsent : labelAbsent T sign α
    · simp only [mixedRaw, if_neg hroot, if_pos habsent]
      intro r x y _ _ _ _
      rfl
    · by_cases hterminal : α.1 = Fin.last m
      · simp only [mixedRaw, if_neg hroot, if_neg habsent, dif_pos hterminal]
        intro r x y _ _ hord _
        simp only [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction]
        have hordinary : complexOrdinaryPart x = complexOrdinaryPart y := by
          funext j
          exact hord j
        rw [hordinary]
      · simpa only [mixedRaw, if_neg hroot, if_neg habsent, dif_neg hterminal] using hprefix sign α

/- Proof sketch. As `layerPrefixRaw_independent`: the central function is independent before band `0`
(`IndependentBefore` at `0` is vacuous); the extraction at band `j` reads the free inputs only through the flag scales of
nodes `≥ j`-relevant arguments (shift monomials from node `j` on, `flagShiftFrom`) and the ordinary part. -/
private lemma mixedRaw_leaf_absent_coefficient_zero {m n : ℕ} {b : Space n}
    {T : PacketTree m n b} {sign : Bool} {ν : Space m}
    (h : labelAbsent T sign (PacketLabel.leaf m ν)) :
    (T.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
  change ∃ (j : Fin m) (hj : j.val + 1 = m),
    ν ⟨j.val, by omega⟩ ∉ T.children sign j (fun i => ν ⟨i.val, by omega⟩) at h
  rcases h with ⟨j, hj, hnot⟩
  have hlastIndex : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
  have hprefix : (fun i : Fin j.val => ν ⟨i.val, by omega⟩) =
      PacketLabel.takePrefix ν j := by
    funext i
    apply congrArg ν
    exact Fin.ext rfl
  have hnot' : ν j ∉ T.children sign j (PacketLabel.takePrefix ν j) := by
    simpa only [hlastIndex, hprefix] using hnot
  exact T.absent_leaf sign ν j hnot'

private lemma mixedRaw_liftedFunction_value_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

/- Proof sketch. As `layerRaw_leaf_value` (Pending/LayerRawLeaf.lean): unfold `mixedRaw` for a leaf label (`Fin.last m ≠ 0`
since `0 < m`); absent ⇒ the coefficient is `0` (`PacketTree.absent_leaf`, `flagCoefficient_value_of_eq_zero`); otherwise
`ordinaryCoefficientLift`. -/
theorem mixedRaw_leaf_value (hm : 0 < m) (central : LiftedFunction (FlagLift F) (n + k)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (ν : Space m) (r) (x : ComplexSpace (n + k))
    (hx : x ∈ (mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν)).domain r) :
    (mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
      (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value (complexOrdinaryPart x) := by
  classical
  have hroot : (PacketLabel.leaf m ν).1 ≠ 0 := by
    change (Fin.last m : Fin (m + 1)) ≠ 0
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  have hlast : (PacketLabel.leaf m ν).1 = Fin.last m := rfl
  by_cases ha : labelAbsent T sign (PacketLabel.leaf m ν)
  · have hraw : mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν) =
        zeroLifted (FlagLift F) (n + k) := by
      unfold mixedRaw
      rw [if_neg hroot, if_pos ha]
    have hc := mixedRaw_leaf_absent_coefficient_zero ha
    calc
      (mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (zeroLifted (FlagLift F) (n + k)).value (hraw ▸ r) x :=
        mixedRaw_liftedFunction_value_transport hraw r x
      _ = (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := by
        rw [flagCoefficient_value_of_eq_zero hc]
        rfl
  · have hleaf : leafExponent (PacketLabel.leaf m ν) hlast = ν := by
      funext i
      rfl
    have hraw : mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν) =
        ordinaryCoefficientLift
          (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν)))
          (FlagLift F) := by
      unfold mixedRaw
      rw [if_neg hroot, if_neg ha, dif_pos hlast, hleaf]
    calc
      (mixedRaw central T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (ordinaryCoefficientLift
            (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν)))
            (FlagLift F)).value (hraw ▸ r) x :=
        mixedRaw_liftedFunction_value_transport hraw r x
      _ = (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := rfl

private theorem mixedRaw_packetChild_fst_ne_zero (j : Fin m) (α : Space j.val) (c : ℝ) :
    (PacketLabel.child j α c).1 ≠ 0 := by
  intro h
  have hcoe := congrArg (fun i : Fin (m + 1) => (i : ℕ)) h
  simp only [PacketLabel.child, Fin.val_zero] at hcoe
  exact Nat.succ_ne_zero _ hcoe

private theorem mixedRaw_labelAbsent_of_not_mem_children {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (ha : c ∉ T.children sign j α) :
    labelAbsent T sign (PacketLabel.child j α c) := by
  have hsuff (idx : Fin (j.val + 1)) (pref : Fin j.val → Fin (j.val + 1))
      (hidx : idx.1 = j.val) (hpref : ∀ i, (pref i).1 = (i : ℕ)) :
      (PacketLabel.child j α c).2 idx ∉
        T.children sign j (fun i => (PacketLabel.child j α c).2 (pref i)) := by
    intro hmem
    have hidx' : idx = Fin.last j.val := by
      apply Fin.ext
      rw [hidx, Fin.val_last]
    have hv : (PacketLabel.child j α c).2 idx = c := by
      simp only [PacketLabel.child, hidx', Fin.snoc_last]
    have hp : (fun i => (PacketLabel.child j α c).2 (pref i)) = α := by
      funext i
      have hpi : pref i = Fin.castSucc i := by
        apply Fin.ext
        rw [hpref i, Fin.val_castSucc]
      simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
    rw [hv, hp] at hmem
    exact ha hmem
  unfold labelAbsent
  refine ⟨j, ?_, ?_⟩
  · simp [PacketLabel.child]
  · exact hsuff _ _ rfl (fun _ => rfl)

/- Proof sketch. As `layerRaw_absent_value`: a child that is not a child is absent (`labelAbsent`), and its band is
positive; `zeroLifted`. -/
theorem mixedRaw_absent_value (central : LiftedFunction (FlagLift F) (n + k)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ) (ha : c ∉ T.children sign j α) (r)
    (x : ComplexSpace (n + k)) :
    (mixedRaw central T prefixRaw sign (PacketLabel.child j α c)).value r x = 0 := by
  have hraw : mixedRaw central T prefixRaw sign (PacketLabel.child j α c) =
      zeroLifted (FlagLift F) (n + k) := by
    unfold mixedRaw
    rw [ite_eq_right (mixedRaw_packetChild_fst_ne_zero j α c)]
    rw [ite_eq_left (mixedRaw_labelAbsent_of_not_mem_children ha)]
  have transport (g : LiftedFunction (FlagLift F) (n + k))
      (hg : g = zeroLifted (FlagLift F) (n + k)) (r : g.Representative) :
      g.value r x = 0 := by
    subst hg
    rfl
  exact transport _ hraw r

end Hilbert16.MixedLayers
