import DynamicallySuboptimal.Splay.SplayExecution
import DynamicallySuboptimal.Splay.SplayStep

/-! The complete run from the specified initial BST realizes the certified
geometric search rows, with the same requests and total path cost. -/

namespace DynamicallySuboptimal.Traversal.Splay

open BST DynamicallySuboptimal.Geometry Snapshot Deque

theorem exists_certified_search_rows {n : ℕ} (T : BSTree n) (X : List (Fin n)) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = cost T X ∧ SearchCertificate ∅ 1 0 rows := by
  obtain ⟨hv,ho⟩ := valid_initial T.tree
  have h := certified_rows_of_steps markedSearchRow (fun _ => rfl) (fun _ => rfl)
    (fun hk v d l => search_step_facts hk v d l) search_step_balance X T (initial T.tree) 1 ∅
    (initial_erase T.tree) hv ho (historyBelow_empty _ _) (initial_dates T.tree)
  simpa only [potential_initial] using h

end DynamicallySuboptimal.Traversal.Splay
