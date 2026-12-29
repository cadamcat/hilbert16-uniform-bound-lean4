import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Positive
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Negative
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Outside
/-!
# Transitions on the bands without bins
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- On the bands without bins the transition remainders of the label's bin extraction decay at the budget. Source: `08-mixed.tex:1138–1225`. -/
theorem MixedWeightedChart.finalTransition_jets (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : X.binLimit ≤ t.band.val) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  by_cases hν : 0 ≤ X.charge t.prefixValues
  · by_cases hmem : X.charge t.prefixValues ∈ X.chargeSet
    · exact FinalTransitionProof.positive_eventually X array R' T E' t ht harray hpres hj hb hν hmem
    · exact FinalTransitionProof.outside_eventually X array R' T t ht harray hpres hj hb hν hmem
  · exact FinalTransitionProof.eventually_of_zero X array R' T t ht
      (funext fun x => FinalTransitionProof.transition_of_neg X array t
        ((X.plan array R').truncation t ht).terms hpres hj hν harray x)

end Hilbert16.MixedLayers
