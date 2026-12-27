import LegalCompact
import SplitMax

/-!
# Selecting an ergodic entropy maximizer

A minimal nonempty compact face exists by the intersection property of
compact sets. Maximizing any clopen coordinate can only give that face
back, so two points in it agree on all clopen tests. No enumeration of
the cylinders or pre-existing decomposition theorem is required.
-/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024


def mix (μ ν ξ : PM) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ E : Set Seq, MeasurableSet E →
    mass E μ = p * mass E ν + (1-p) * mass E ξ

def face (D K : Set PM) : Prop :=
  K ⊆ D ∧ K.Nonempty ∧ IsClosed K ∧
  ∀ μ ∈ K, ∀ ν ∈ D, ∀ ξ ∈ D, mix μ ν ξ → ν ∈ K ∧ ξ ∈ K

theorem minimal_face (D : Set PM) (hd : IsClosed D) (hn : D.Nonempty) :
    ∃ K : Set PM, Minimal (face D) K := by
  have start : face D D := ⟨Set.Subset.rfl,hn,hd,fun _ _ _ h _ g _ => ⟨h,g⟩⟩
  suffices h : ∀ c ⊆ {K | face D K}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ {K | face D K}, ∀ s ∈ c, lb ⊆ s by
    obtain ⟨K,_,hk⟩ := zorn_superset_nonempty _ h D start
    exact ⟨K,hk⟩
  intro c sub chain non
  have good (K) (h : K ∈ c) : face D K := sub h
  have cl (K) (h : K ∈ c) := (good K h).2.2.1
  have directed : DirectedOn (fun x y => x ⊇ y) c := by
    intro X hx Y hy
    rcases chain.total hx hy with h|h
    · exact ⟨X,hx,Set.Subset.rfl,h⟩
    · exact ⟨Y,hy,h,Set.Subset.rfl⟩
  have inst : Nonempty (↥c) := non.to_subtype
  have nz := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    directed (fun K hk => (good K hk).2.1) (fun K hk => (cl K hk).isCompact) cl
  obtain ⟨K,hK⟩ := non
  refine ⟨⋂₀ c, ⟨(Set.sInter_subset_of_mem hK).trans (good K hK).1,nz,
    isClosed_sInter cl,?_⟩, fun _ h => Set.sInter_subset_of_mem h⟩
  intro μ hμ ν hν ξ hξ hm
  have incl (U) (hu : U ∈ c) :=
    (good U hu).2.2.2 μ (Set.mem_sInter.mp hμ U hu) ν hν ξ hξ hm
  exact ⟨Set.mem_sInter.mpr fun U hu => (incl U hu).1,
    Set.mem_sInter.mpr fun U hu => (incl U hu).2⟩

theorem unique_minimal {D K : Set PM} (hm : Minimal (face D) K) :
    K.Subsingleton := by
  intro μ hμ ν hν
  apply ProbabilityMeasure.toMeasure_injective
  apply clopen_ext
  intro E hE
  obtain ⟨sub,ne,cl,comp⟩ := hm.1
  obtain ⟨ρ,hρ,best⟩ := cl.isCompact.exists_isMaxOn ne (continuous_mass E hE).continuousOn
  let A := K ∩ {x | mass E x = mass E ρ}
  have ha : face D A := by
    refine ⟨fun _ h => sub h.1,⟨ρ,hρ,rfl⟩,
      cl.inter (isClosed_eq (continuous_mass E hE) continuous_const),?_⟩
    rintro x ⟨hx,eq⟩ y hy z hz mix'
    have ⟨yl,zl⟩ := comp x hx y hy z hz mix'
    obtain ⟨p,hp,hu,he⟩ := mix'
    have hy' : 0 ≤ p * (mass E ρ - mass E y) := mul_nonneg hp.le (sub_nonneg.mpr (best yl))
    have hz' : 0 ≤ (1-p) * (mass E ρ - mass E z) :=
      mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (best zl))
    change mass E x = mass E ρ at eq
    have ey : p * (mass E ρ - mass E y) = 0 := by linarith only [he E hE.1.measurableSet,eq,hy',hz']
    have ez : (1-p) * (mass E ρ - mass E z) = 0 := by linarith only [he E hE.1.measurableSet,eq,hy',hz']
    exact ⟨⟨yl,(sub_eq_zero.mp ((mul_eq_zero.mp ey).resolve_left hp.ne')).symm⟩,
      ⟨zl,(sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (sub_pos.mpr hu).ne')).symm⟩⟩
  have e := hm.eq_of_ge ha (Set.inter_subset_left : A ⊆ K)
  have em : μ ∈ A := e ▸ hμ
  have en : ν ∈ A := e ▸ hν
  exact Eq.trans em.2 (Eq.symm en.2)

theorem available_of_level (M : Marking) {r : ℝ} (hr : 0 < r)
    (ne : (level M r).Nonempty) : Available M := by
  obtain ⟨h,le,non,best⟩ := maximize M ne
  obtain ⟨K,hK⟩ := minimal_face _ (level_closed M h) non
  obtain ⟨μ,hμ⟩ := hK.1.2.1
  have ⟨hl,hh⟩ := hK.1.1 hμ
  have erg : Ergodic S μ := by
    by_contra neg
    obtain ⟨ν,ξ,pν,pξ,lν,lξ,vν,vξ,neq,mix'⟩ := split_max hl hh best neg
    have pair := hK.1.2.2.2 μ hμ ⟨ν,pν⟩ ⟨lν,vν⟩ ⟨ξ,pξ⟩ ⟨lξ,vξ⟩ mix'
    exact neq (congrArg ProbabilityMeasure.toMeasure (unique_minimal hK pair.1 pair.2))
  exact ⟨Seq,inferInstance,μ,inferInstance,S,digit,digit_meas,erg,⟨h,hr.trans_le le,hh⟩,hl.2⟩

#print axioms minimal_face
#print axioms unique_minimal
#print axioms available_of_level
end PathSource
