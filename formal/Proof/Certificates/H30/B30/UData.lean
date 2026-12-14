module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataExc0
public import Proof.Certificates.H30.B30.UDataExc1
public import Proof.Certificates.H30.B30.UDataExc2
public import Proof.Certificates.H30.B30.UDataExc3
public import Proof.Certificates.H30.B30.UDataExc4
public import Proof.Certificates.H30.B30.UDataExc5
public import Proof.Certificates.H30.B30.UDataExc6
public import Proof.Certificates.H30.B30.UDataExc7
public import Proof.Certificates.H30.B30.UDataExc8
public import Proof.Certificates.H30.B30.UDataExc9
public import Proof.Certificates.H30.B30.UDataExc10
public import Proof.Certificates.H30.B30.UDataExc11
public import Proof.Certificates.H30.B30.UDataExc12
public import Proof.Certificates.H30.B30.UDataExc13
public import Proof.Certificates.H30.B30.UDataExc14
public import Proof.Certificates.H30.B30.UDataExc15
public import Proof.Certificates.H30.B30.UDataExc16
public import Proof.Certificates.H30.B30.UDataNear
public import Proof.Certificates.H30.B30.UDataCands0
public import Proof.Certificates.H30.B30.UDataCands1
public import Proof.Certificates.H30.B30.UDataCands2
public import Proof.Certificates.H30.B30.UDataCands3
public import Proof.Certificates.H30.B30.UDataCands4
public import Proof.Certificates.H30.B30.UDataCands5
public import Proof.Certificates.H30.B30.UDataCands6
public import Proof.Certificates.H30.B30.UDataIvs0
public import Proof.Certificates.H30.B30.UDataIvs1
public import Proof.Certificates.H30.B30.UDataIvs2
public import Proof.Certificates.H30.B30.UDataIvs3
public import Proof.Certificates.H30.B30.UDataIvs4
public import Proof.Certificates.H30.B30.UDataIvs5
public import Proof.Certificates.H30.B30.UDataIvs6
public import Proof.Certificates.H30.B30.UDataIvs7
public import Proof.Certificates.H30.B30.UDataIvs8
public import Proof.Certificates.H30.B30.UDataIvs9
public import Proof.Certificates.H30.B30.UDataIvs10
public import Proof.Certificates.H30.B30.UDataIvs11
public import Proof.Certificates.H30.B30.UDataIvs12
public import Proof.Certificates.H30.B30.UDataIvs13
public import Proof.Certificates.H30.B30.UDataIvs14
public import Proof.Certificates.H30.B30.UDataIvs15
public import Proof.Certificates.H30.B30.UDataIvs16
public import Proof.Certificates.H30.B30.UDataIvs17
public import Proof.Certificates.H30.B30.UDataIvs18
public import Proof.Certificates.H30.B30.UDataIvs19
public import Proof.Certificates.H30.B30.UDataIvs20
public import Proof.Certificates.H30.B30.UDataIvs21
public import Proof.Certificates.H30.B30.UDataIvs22
public import Proof.Certificates.H30.B30.UDataIvs23
public import Proof.Certificates.H30.B30.UDataIvs24
public import Proof.Certificates.H30.B30.UDataIvs25
public import Proof.Certificates.H30.B30.UDataIvs26
public import Proof.Certificates.H30.B30.UDataIvs27
public import Proof.Certificates.H30.B30.UDataIvs28
public import Proof.Certificates.H30.B30.UDataIvs29
public import Proof.Certificates.H30.B30.UDataIvs30
public import Proof.Certificates.H30.B30.UDataIvs31
public import Proof.Certificates.H30.B30.UDataIvs32
public import Proof.Certificates.H30.B30.UDataIvs33
public import Proof.Certificates.H30.B30.UDataAux

@[expose] public section

namespace leanSphincs.Security.Unified

set_option exponentiation.threshold 512
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def excTabs_h30_b30 : List HingeTableCert := excTabs_h30_b30_0 ++ excTabs_h30_b30_1 ++ excTabs_h30_b30_2 ++ excTabs_h30_b30_3 ++ excTabs_h30_b30_4 ++ excTabs_h30_b30_5 ++ excTabs_h30_b30_6 ++ excTabs_h30_b30_7 ++ excTabs_h30_b30_8 ++ excTabs_h30_b30_9 ++ excTabs_h30_b30_10 ++ excTabs_h30_b30_11 ++ excTabs_h30_b30_12 ++ excTabs_h30_b30_13 ++ excTabs_h30_b30_14 ++ excTabs_h30_b30_15 ++ excTabs_h30_b30_16 ++ excTabs_h30_b30_17 ++ excTabs_h30_b30_18 ++ excTabs_h30_b30_19 ++ excTabs_h30_b30_20 ++ excTabs_h30_b30_21 ++ excTabs_h30_b30_22 ++ excTabs_h30_b30_23 ++ excTabs_h30_b30_24 ++ excTabs_h30_b30_25 ++ excTabs_h30_b30_26 ++ excTabs_h30_b30_27 ++ excTabs_h30_b30_28 ++ excTabs_h30_b30_29 ++ excTabs_h30_b30_30 ++ excTabs_h30_b30_31 ++ excTabs_h30_b30_32 ++ excTabs_h30_b30_33 ++ excTabs_h30_b30_34 ++ excTabs_h30_b30_35 ++ excTabs_h30_b30_36 ++ excTabs_h30_b30_37 ++ excTabs_h30_b30_38 ++ excTabs_h30_b30_39 ++ excTabs_h30_b30_40 ++ excTabs_h30_b30_41 ++ excTabs_h30_b30_42 ++ excTabs_h30_b30_43 ++ excTabs_h30_b30_44 ++ excTabs_h30_b30_45 ++ excTabs_h30_b30_46 ++ excTabs_h30_b30_47 ++ excTabs_h30_b30_48 ++ excTabs_h30_b30_49 ++ excTabs_h30_b30_50 ++ excTabs_h30_b30_51 ++ excTabs_h30_b30_52 ++ excTabs_h30_b30_53 ++ excTabs_h30_b30_54 ++ excTabs_h30_b30_55 ++ excTabs_h30_b30_56 ++ excTabs_h30_b30_57 ++ excTabs_h30_b30_58 ++ excTabs_h30_b30_59 ++ excTabs_h30_b30_60 ++ excTabs_h30_b30_61 ++ excTabs_h30_b30_62 ++ excTabs_h30_b30_63 ++ excTabs_h30_b30_64 ++ excTabs_h30_b30_65 ++ excTabs_h30_b30_66 ++ excTabs_h30_b30_67

def deltaCands_h30_b30 : List DeltaCandCert := deltaCands_h30_b30_0 ++ deltaCands_h30_b30_1 ++ deltaCands_h30_b30_2 ++ deltaCands_h30_b30_3 ++ deltaCands_h30_b30_4 ++ deltaCands_h30_b30_5 ++ deltaCands_h30_b30_6 ++ deltaCands_h30_b30_7 ++ deltaCands_h30_b30_8 ++ deltaCands_h30_b30_9 ++ deltaCands_h30_b30_10 ++ deltaCands_h30_b30_11 ++ deltaCands_h30_b30_12 ++ deltaCands_h30_b30_13 ++ deltaCands_h30_b30_14 ++ deltaCands_h30_b30_15 ++ deltaCands_h30_b30_16 ++ deltaCands_h30_b30_17 ++ deltaCands_h30_b30_18 ++ deltaCands_h30_b30_19 ++ deltaCands_h30_b30_20 ++ deltaCands_h30_b30_21 ++ deltaCands_h30_b30_22 ++ deltaCands_h30_b30_23 ++ deltaCands_h30_b30_24 ++ deltaCands_h30_b30_25 ++ deltaCands_h30_b30_26 ++ deltaCands_h30_b30_27 ++ deltaCands_h30_b30_28 ++ deltaCands_h30_b30_29 ++ deltaCands_h30_b30_30 ++ deltaCands_h30_b30_31 ++ deltaCands_h30_b30_32 ++ deltaCands_h30_b30_33 ++ deltaCands_h30_b30_34 ++ deltaCands_h30_b30_35 ++ deltaCands_h30_b30_36 ++ deltaCands_h30_b30_37 ++ deltaCands_h30_b30_38 ++ deltaCands_h30_b30_39 ++ deltaCands_h30_b30_40 ++ deltaCands_h30_b30_41 ++ deltaCands_h30_b30_42 ++ deltaCands_h30_b30_43 ++ deltaCands_h30_b30_44 ++ deltaCands_h30_b30_45 ++ deltaCands_h30_b30_46 ++ deltaCands_h30_b30_47 ++ deltaCands_h30_b30_48 ++ deltaCands_h30_b30_49 ++ deltaCands_h30_b30_50 ++ deltaCands_h30_b30_51 ++ deltaCands_h30_b30_52 ++ deltaCands_h30_b30_53 ++ deltaCands_h30_b30_54 ++ deltaCands_h30_b30_55 ++ deltaCands_h30_b30_56 ++ deltaCands_h30_b30_57 ++ deltaCands_h30_b30_58 ++ deltaCands_h30_b30_59 ++ deltaCands_h30_b30_60 ++ deltaCands_h30_b30_61 ++ deltaCands_h30_b30_62 ++ deltaCands_h30_b30_63 ++ deltaCands_h30_b30_64 ++ deltaCands_h30_b30_65 ++ deltaCands_h30_b30_66 ++ deltaCands_h30_b30_67 ++ deltaCands_h30_b30_68 ++ deltaCands_h30_b30_69 ++ deltaCands_h30_b30_70 ++ deltaCands_h30_b30_71 ++ deltaCands_h30_b30_72 ++ deltaCands_h30_b30_73 ++ deltaCands_h30_b30_74 ++ deltaCands_h30_b30_75 ++ deltaCands_h30_b30_76 ++ deltaCands_h30_b30_77 ++ deltaCands_h30_b30_78 ++ deltaCands_h30_b30_79 ++ deltaCands_h30_b30_80

def intervals_h30_b30 : List IntervalCert := (((((((intervals_h30_b30_0 ++ intervals_h30_b30_1) ++ (intervals_h30_b30_2 ++ (intervals_h30_b30_3 ++ intervals_h30_b30_4))) ++ ((intervals_h30_b30_5 ++ intervals_h30_b30_6) ++ (intervals_h30_b30_7 ++ (intervals_h30_b30_8 ++ intervals_h30_b30_9)))) ++ (((intervals_h30_b30_10 ++ intervals_h30_b30_11) ++ (intervals_h30_b30_12 ++ (intervals_h30_b30_13 ++ intervals_h30_b30_14))) ++ ((intervals_h30_b30_15 ++ (intervals_h30_b30_16 ++ intervals_h30_b30_17)) ++ (intervals_h30_b30_18 ++ (intervals_h30_b30_19 ++ intervals_h30_b30_20))))) ++ ((((intervals_h30_b30_21 ++ intervals_h30_b30_22) ++ (intervals_h30_b30_23 ++ (intervals_h30_b30_24 ++ intervals_h30_b30_25))) ++ ((intervals_h30_b30_26 ++ intervals_h30_b30_27) ++ (intervals_h30_b30_28 ++ (intervals_h30_b30_29 ++ intervals_h30_b30_30)))) ++ (((intervals_h30_b30_31 ++ intervals_h30_b30_32) ++ (intervals_h30_b30_33 ++ (intervals_h30_b30_34 ++ intervals_h30_b30_35))) ++ ((intervals_h30_b30_36 ++ (intervals_h30_b30_37 ++ intervals_h30_b30_38)) ++ (intervals_h30_b30_39 ++ (intervals_h30_b30_40 ++ intervals_h30_b30_41)))))) ++ (((((intervals_h30_b30_42 ++ intervals_h30_b30_43) ++ (intervals_h30_b30_44 ++ (intervals_h30_b30_45 ++ intervals_h30_b30_46))) ++ ((intervals_h30_b30_47 ++ intervals_h30_b30_48) ++ (intervals_h30_b30_49 ++ (intervals_h30_b30_50 ++ intervals_h30_b30_51)))) ++ (((intervals_h30_b30_52 ++ intervals_h30_b30_53) ++ (intervals_h30_b30_54 ++ (intervals_h30_b30_55 ++ intervals_h30_b30_56))) ++ ((intervals_h30_b30_57 ++ (intervals_h30_b30_58 ++ intervals_h30_b30_59)) ++ (intervals_h30_b30_60 ++ (intervals_h30_b30_61 ++ intervals_h30_b30_62))))) ++ ((((intervals_h30_b30_63 ++ intervals_h30_b30_64) ++ (intervals_h30_b30_65 ++ (intervals_h30_b30_66 ++ intervals_h30_b30_67))) ++ ((intervals_h30_b30_68 ++ intervals_h30_b30_69) ++ (intervals_h30_b30_70 ++ (intervals_h30_b30_71 ++ intervals_h30_b30_72)))) ++ (((intervals_h30_b30_73 ++ intervals_h30_b30_74) ++ (intervals_h30_b30_75 ++ (intervals_h30_b30_76 ++ intervals_h30_b30_77))) ++ ((intervals_h30_b30_78 ++ (intervals_h30_b30_79 ++ intervals_h30_b30_80)) ++ (intervals_h30_b30_81 ++ (intervals_h30_b30_82 ++ intervals_h30_b30_83))))))) ++ ((((((intervals_h30_b30_84 ++ intervals_h30_b30_85) ++ (intervals_h30_b30_86 ++ (intervals_h30_b30_87 ++ intervals_h30_b30_88))) ++ ((intervals_h30_b30_89 ++ intervals_h30_b30_90) ++ (intervals_h30_b30_91 ++ (intervals_h30_b30_92 ++ intervals_h30_b30_93)))) ++ (((intervals_h30_b30_94 ++ intervals_h30_b30_95) ++ (intervals_h30_b30_96 ++ (intervals_h30_b30_97 ++ intervals_h30_b30_98))) ++ ((intervals_h30_b30_99 ++ (intervals_h30_b30_100 ++ intervals_h30_b30_101)) ++ (intervals_h30_b30_102 ++ (intervals_h30_b30_103 ++ intervals_h30_b30_104))))) ++ ((((intervals_h30_b30_105 ++ intervals_h30_b30_106) ++ (intervals_h30_b30_107 ++ (intervals_h30_b30_108 ++ intervals_h30_b30_109))) ++ ((intervals_h30_b30_110 ++ intervals_h30_b30_111) ++ (intervals_h30_b30_112 ++ (intervals_h30_b30_113 ++ intervals_h30_b30_114)))) ++ (((intervals_h30_b30_115 ++ intervals_h30_b30_116) ++ (intervals_h30_b30_117 ++ (intervals_h30_b30_118 ++ intervals_h30_b30_119))) ++ ((intervals_h30_b30_120 ++ (intervals_h30_b30_121 ++ intervals_h30_b30_122)) ++ (intervals_h30_b30_123 ++ (intervals_h30_b30_124 ++ intervals_h30_b30_125)))))) ++ (((((intervals_h30_b30_126 ++ intervals_h30_b30_127) ++ (intervals_h30_b30_128 ++ (intervals_h30_b30_129 ++ intervals_h30_b30_130))) ++ ((intervals_h30_b30_131 ++ intervals_h30_b30_132) ++ (intervals_h30_b30_133 ++ (intervals_h30_b30_134 ++ intervals_h30_b30_135)))) ++ (((intervals_h30_b30_136 ++ intervals_h30_b30_137) ++ (intervals_h30_b30_138 ++ (intervals_h30_b30_139 ++ intervals_h30_b30_140))) ++ ((intervals_h30_b30_141 ++ (intervals_h30_b30_142 ++ intervals_h30_b30_143)) ++ (intervals_h30_b30_144 ++ (intervals_h30_b30_145 ++ intervals_h30_b30_146))))) ++ ((((intervals_h30_b30_147 ++ intervals_h30_b30_148) ++ (intervals_h30_b30_149 ++ (intervals_h30_b30_150 ++ intervals_h30_b30_151))) ++ ((intervals_h30_b30_152 ++ intervals_h30_b30_153) ++ (intervals_h30_b30_154 ++ (intervals_h30_b30_155 ++ intervals_h30_b30_156)))) ++ (((intervals_h30_b30_157 ++ intervals_h30_b30_158) ++ (intervals_h30_b30_159 ++ (intervals_h30_b30_160 ++ intervals_h30_b30_161))) ++ ((intervals_h30_b30_162 ++ (intervals_h30_b30_163 ++ intervals_h30_b30_164)) ++ (intervals_h30_b30_165 ++ (intervals_h30_b30_166 ++ intervals_h30_b30_167))))))))

def cert_h30_b30 : UnifiedCert where
  qCut := 730750818665451459101842416358141509827966271487
  envExc := envExc_h30_b30
  envDelta := envDelta_h30_b30
  exactN6 := exactN6_h30_b30
  excTabs := excTabs_h30_b30
  nearTabs := nearTabs_h30_b30
  p1Tabs := p1Tabs_h30_b30
  deltaCands := deltaCands_h30_b30
  intervals := intervals_h30_b30

end leanSphincs.Security.Unified
