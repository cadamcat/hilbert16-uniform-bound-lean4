import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.Retest.FormalArray
/-! # The transition function after the outer leading node -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A child of a prefix that lies among the children of that prefix is a present label. -/
theorem not_labelAbsent_child_local {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (hc : c ∈ T.children sign j α) :
    ¬ labelAbsent_local T sign (PacketLabel.child j α c) := by
  rintro ⟨j', h, hnot⟩
  have hj' : j' = j := by
    apply Fin.ext
    have hv : j'.val + 1 = j.val + 1 := h
    omega
  cases hj'
  apply hnot
  have hprefix : (fun i : Fin j.val =>
      ((Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i))) = α := by
    funext i
    simp
  change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈ T.children sign j
    (fun i : Fin j.val => ((Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i)))
  rw [Fin.snoc_last, hprefix]
  exact hc

/-- After the outer leading node, at a present parent whose children `terms` are children of the
tree and not terminal, the transition function is the prefix value of the parent minus the
extracted exponentials times the prefix values of the children.

Proof sketch: unfold `additiveTransitionFun`, `additiveRawFun` (`PrefixTransitionDefs.lean`). Parent
label `⟨t.band.castSucc, t.prefixValues⟩`: node `≠ 0` (`i < t.band`), present (`hpres`), not terminal
(`t.band.isLt`), after the lead: the last branch, `additivePrefixValue … t.band.val _ t.prefixValues`
(as `layerRawFun_of_later_parent`, `OneRateLayers/Pending/LaterTransitionJets.lean`). Child
`PacketLabel.child t.band t.prefixValues c = ⟨⟨t.band.val + 1, _⟩, Fin.snoc …⟩`
(`Blueprint/PacketCoefficients.lean:30`): node `≠ 0` (`packetChild_fst_ne_zero_local`), present since
`c` is a child (`labelAbsent_local`, `ChargeChart.lean:1166`: the last entry is `c`, its prefix is
`t.prefixValues`; `Fin.snoc_last`, `Fin.snoc_castSucc`), not terminal (`hlast`), after the lead: the last
branch. Proof-irrelevant `≤ m` arguments: `rfl`/`congr 1`. Source: `06-additive.tex:1366–1434`. -/
theorem additiveTransitionFun_later_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (hlast : t.band.val + 1 < m) (x : ComplexSpace (n + k)) :
    additiveTransitionFun hmodel X G word t terms x =
      additivePrefixValue hmodel X G word t.sign t.band.val (le_of_lt t.band.isLt) t.prefixValues x -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
          additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
            (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x := by
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have h0 : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = 0 := by
    intro h
    have hval : t.band.val = 0 := Fin.ext_iff.mp h
    omega
  have hlast' : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have hval : t.band.castSucc.val = m := Fin.ext_iff.mp h
    have hcs : t.band.castSucc.val = t.band.val := rfl
    have hlt : t.band.val < m := t.band.isLt
    omega
  have hnle : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤
      (additiveOuterLeadNode hmodel G).val := by
    intro hle
    have hv : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val = t.band.val := rfl
    omega
  have hraw : additiveRawFun hmodel X G word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      additivePrefixValue hmodel X G word t.sign t.band.val (le_of_lt t.band.isLt)
        t.prefixValues x := by
    unfold additiveRawFun
    rw [if_neg h0, if_neg hpres, dif_neg hlast', if_neg hnle]
    rfl
  have hchild : ∀ c ∈ terms, additiveRawFun hmodel X G word t.sign
      (PacketLabel.child t.band t.prefixValues c) x =
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x := by
    intro c hc
    have hc0 : ¬ (PacketLabel.child t.band t.prefixValues c).1 = 0 :=
      packetChild_fst_ne_zero_local t.band t.prefixValues c
    have hcpres := not_labelAbsent_child_local (hterms c hc)
    have hcl : ¬ (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m := by
      intro h
      have hv : t.band.val + 1 = m := Fin.ext_iff.mp h
      omega
    have hcle : ¬ (PacketLabel.child t.band t.prefixValues c).1.val ≤
        (additiveOuterLeadNode hmodel G).val := by
      intro hle
      have hv : (PacketLabel.child t.band t.prefixValues c).1.val = t.band.val + 1 := rfl
      omega
    unfold additiveRawFun
    rw [if_neg hc0, if_neg hcpres, dif_neg hcl, if_neg hcle]
    rfl
  unfold additiveTransitionFun
  rw [hraw]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [hchild c hc]

end Hilbert16.AdditiveA
