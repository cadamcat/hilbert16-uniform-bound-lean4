import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalInput
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalPlanRoom
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.Retest.FormalArray
/-! # The transition function at the band before the last -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Prefix values at equal bands with the same coordinates agree. -/
theorem additivePrefixValue_congr_band (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {j j' : ℕ} (h : j = j') (hj : j ≤ m) (hj' : j' ≤ m) (α : Space j) (α' : Space j')
    (hα : ∀ i : Fin j', α' i = α ⟨i.val, h ▸ i.isLt⟩) :
    additivePrefixValue hmodel X G word sign j hj α = additivePrefixValue hmodel X G word sign j' hj' α' := by
  subst h
  have : α' = α := funext fun i => hα i
  subst this
  rfl

/-- At the band before the last, at an input whose ordinary part lies in the plan room of the initial working
request, the transition function is the prefix value of the parent minus the extracted exponentials times the
band-`m` prefix values of the children (the terminal raw functions there, `additiveTerminal_raw_eq_prefixValue`).
Source: `06-additive.tex:1366–1434,1713–1748`. -/
theorem additiveTransitionFun_last_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (hlab : ∀ c ∈ terms, (buildInitialPlan_local ((additivePrefixJet hmodel X G word
      (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R').working.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues c))
    (hlast : t.band.val + 1 = m) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word)
      (buildInitialPlan_local ((additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working) :
    additiveTransitionFun hmodel X G word t terms x =
      additivePrefixValue hmodel X G word t.sign t.band.val (le_of_lt t.band.isLt) t.prefixValues x -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
          additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_eq hlast)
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
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_eq hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x := by
    intro c hc
    have hcl : (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m := Fin.ext hlast
    rw [additiveTerminal_raw_eq_prefixValue hmodel X G word R' t.sign _ hcl (hlab c hc)
      (not_labelAbsent_child_local (hterms c hc)) x hx]
    exact additivePrefixValue_congr_band hmodel X G word t.sign hlast.symm le_rfl (le_of_eq hlast)
      (leafExponent_local (PacketLabel.child t.band t.prefixValues c) hcl)
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (fun i => rfl) ▸ rfl
  unfold additiveTransitionFun
  rw [hraw]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [hchild c hc]

/-- The transition function with the prefix values of the children at band `j + 1 ≤ m`. -/
def additivePrefixTransitionFun (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (t : TransitionRequest m)
    (hlast : t.band.val + 1 ≤ m) (terms : Finset ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  additivePrefixValue hmodel X G word t.sign t.band.val (le_of_lt t.band.isLt) t.prefixValues x -
    ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) hlast
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x

/-- At the band before the last, the transition function agrees near every test input with the transition function
of the band-`m` prefix values of the children. -/
theorem additiveTransitionFun_eventuallyEq_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hlast : t.band.val + 1 = m) :
    EventuallyInThreshold T fun _ H =>
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        additiveTransitionFun hmodel X G word t
            ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms
          =ᶠ[nhds ((T.test i).input z)]
        additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast)
          ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms := by
  classical
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  refine ⟨0, ⟨[]⟩, fun e he => by simp at he, fun K H _ _ i z hz _ => ?_⟩
  have hopen := (isOpen_additivePlanRoom hmodel X G word (additiveChartData G)
    (additivePrefixData_mk hmodel X G word)
    (buildInitialPlan_local ((additivePrefixJet hmodel X G word
      (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working).preimage
    (continuous_complexOrdinaryPart_local (n := n) (k := k))
  filter_upwards [hopen.mem_nhds (additive_testInput_mem_planRoom hmodel X G word R' T i t.sign t.band z hz.1)]
    with y hy
  exact additiveTransitionFun_last_eq hmodel X G word R' t hband hpres tr.terms
    (fun c hc => ((tr.exact_terms c).mp hc).1)
    (fun c hc => Or.inr ⟨
      ⟨t.sign, PacketLabel.child t.band t.prefixValues c, none, t.band, .fringe⟩,
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').child_use
        t ht c hc, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) hlast y hy

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additiveTransitionFun_eventuallyEq_last
