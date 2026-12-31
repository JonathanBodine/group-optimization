import GeneralDeltaIP.CliqueScalarGraph.Choices
import GeneralDeltaIP.CliqueContacts.Results
import GeneralDeltaIP.CliqueScalar.Results

/-! # Local contact graphs for scalar gains -/

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem scalarGraph : ScalarGraph := scalarGraph_of_choices contactPairs scalarDichotomy

end GroupOptimization.GeneralDeltaIP.Clique
