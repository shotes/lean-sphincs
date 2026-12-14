module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataExc0
public import Proof.Certificates.H30.B20.UDataExc1
public import Proof.Certificates.H30.B20.UDataExc2
public import Proof.Certificates.H30.B20.UDataExc3
public import Proof.Certificates.H30.B20.UDataNear
public import Proof.Certificates.H30.B20.UDataCands0
public import Proof.Certificates.H30.B20.UDataIvs0
public import Proof.Certificates.H30.B20.UDataIvs1
public import Proof.Certificates.H30.B20.UDataIvs2
public import Proof.Certificates.H30.B20.UDataIvs3
public import Proof.Certificates.H30.B20.UDataIvs4
public import Proof.Certificates.H30.B20.UDataIvs5
public import Proof.Certificates.H30.B20.UDataIvs6
public import Proof.Certificates.H30.B20.UDataIvs7
public import Proof.Certificates.H30.B20.UDataIvs8
public import Proof.Certificates.H30.B20.UDataIvs9
public import Proof.Certificates.H30.B20.UDataIvs10
public import Proof.Certificates.H30.B20.UDataIvs11
public import Proof.Certificates.H30.B20.UDataIvs12
public import Proof.Certificates.H30.B20.UDataIvs13
public import Proof.Certificates.H30.B20.UDataIvs14
public import Proof.Certificates.H30.B20.UDataIvs15
public import Proof.Certificates.H30.B20.UDataIvs16
public import Proof.Certificates.H30.B20.UDataIvs17
public import Proof.Certificates.H30.B20.UDataIvs18
public import Proof.Certificates.H30.B20.UDataIvs19
public import Proof.Certificates.H30.B20.UDataIvs20
public import Proof.Certificates.H30.B20.UDataIvs21
public import Proof.Certificates.H30.B20.UDataIvs22
public import Proof.Certificates.H30.B20.UDataIvs23
public import Proof.Certificates.H30.B20.UDataIvs24
public import Proof.Certificates.H30.B20.UDataIvs25
public import Proof.Certificates.H30.B20.UDataIvs26
public import Proof.Certificates.H30.B20.UDataIvs27
public import Proof.Certificates.H30.B20.UDataIvs28
public import Proof.Certificates.H30.B20.UDataIvs29
public import Proof.Certificates.H30.B20.UDataIvs30
public import Proof.Certificates.H30.B20.UDataIvs31
public import Proof.Certificates.H30.B20.UDataIvs32
public import Proof.Certificates.H30.B20.UDataIvs33
public import Proof.Certificates.H30.B20.UDataIvs34
public import Proof.Certificates.H30.B20.UDataIvs35
public import Proof.Certificates.H30.B20.UDataIvs36
public import Proof.Certificates.H30.B20.UDataIvs37
public import Proof.Certificates.H30.B20.UDataIvs38
public import Proof.Certificates.H30.B20.UDataAux

@[expose] public section

namespace leanSphincs.Security.Unified

set_option exponentiation.threshold 512
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def excTabs_h30_b20 : List HingeTableCert := excTabs_h30_b20_0 ++ excTabs_h30_b20_1 ++ excTabs_h30_b20_2 ++ excTabs_h30_b20_3 ++ excTabs_h30_b20_4 ++ excTabs_h30_b20_5 ++ excTabs_h30_b20_6 ++ excTabs_h30_b20_7 ++ excTabs_h30_b20_8 ++ excTabs_h30_b20_9 ++ excTabs_h30_b20_10 ++ excTabs_h30_b20_11 ++ excTabs_h30_b20_12

def deltaCands_h30_b20 : List DeltaCandCert := deltaCands_h30_b20_0 ++ deltaCands_h30_b20_1 ++ deltaCands_h30_b20_2

def intervals_h30_b20 : List IntervalCert := (((((((intervals_h30_b20_0 ++ (intervals_h30_b20_1 ++ intervals_h30_b20_2)) ++ (intervals_h30_b20_3 ++ (intervals_h30_b20_4 ++ intervals_h30_b20_5))) ++ ((intervals_h30_b20_6 ++ (intervals_h30_b20_7 ++ intervals_h30_b20_8)) ++ (intervals_h30_b20_9 ++ (intervals_h30_b20_10 ++ intervals_h30_b20_11)))) ++ (((intervals_h30_b20_12 ++ (intervals_h30_b20_13 ++ intervals_h30_b20_14)) ++ (intervals_h30_b20_15 ++ (intervals_h30_b20_16 ++ intervals_h30_b20_17))) ++ ((intervals_h30_b20_18 ++ (intervals_h30_b20_19 ++ intervals_h30_b20_20)) ++ (intervals_h30_b20_21 ++ (intervals_h30_b20_22 ++ intervals_h30_b20_23))))) ++ ((((intervals_h30_b20_24 ++ (intervals_h30_b20_25 ++ intervals_h30_b20_26)) ++ (intervals_h30_b20_27 ++ (intervals_h30_b20_28 ++ intervals_h30_b20_29))) ++ ((intervals_h30_b20_30 ++ (intervals_h30_b20_31 ++ intervals_h30_b20_32)) ++ (intervals_h30_b20_33 ++ (intervals_h30_b20_34 ++ intervals_h30_b20_35)))) ++ (((intervals_h30_b20_36 ++ (intervals_h30_b20_37 ++ intervals_h30_b20_38)) ++ (intervals_h30_b20_39 ++ (intervals_h30_b20_40 ++ intervals_h30_b20_41))) ++ ((intervals_h30_b20_42 ++ (intervals_h30_b20_43 ++ intervals_h30_b20_44)) ++ (intervals_h30_b20_45 ++ (intervals_h30_b20_46 ++ intervals_h30_b20_47)))))) ++ (((((intervals_h30_b20_48 ++ (intervals_h30_b20_49 ++ intervals_h30_b20_50)) ++ (intervals_h30_b20_51 ++ (intervals_h30_b20_52 ++ intervals_h30_b20_53))) ++ ((intervals_h30_b20_54 ++ (intervals_h30_b20_55 ++ intervals_h30_b20_56)) ++ (intervals_h30_b20_57 ++ (intervals_h30_b20_58 ++ intervals_h30_b20_59)))) ++ (((intervals_h30_b20_60 ++ (intervals_h30_b20_61 ++ intervals_h30_b20_62)) ++ (intervals_h30_b20_63 ++ (intervals_h30_b20_64 ++ intervals_h30_b20_65))) ++ ((intervals_h30_b20_66 ++ (intervals_h30_b20_67 ++ intervals_h30_b20_68)) ++ (intervals_h30_b20_69 ++ (intervals_h30_b20_70 ++ intervals_h30_b20_71))))) ++ ((((intervals_h30_b20_72 ++ (intervals_h30_b20_73 ++ intervals_h30_b20_74)) ++ (intervals_h30_b20_75 ++ (intervals_h30_b20_76 ++ intervals_h30_b20_77))) ++ ((intervals_h30_b20_78 ++ (intervals_h30_b20_79 ++ intervals_h30_b20_80)) ++ (intervals_h30_b20_81 ++ (intervals_h30_b20_82 ++ intervals_h30_b20_83)))) ++ (((intervals_h30_b20_84 ++ (intervals_h30_b20_85 ++ intervals_h30_b20_86)) ++ (intervals_h30_b20_87 ++ (intervals_h30_b20_88 ++ intervals_h30_b20_89))) ++ ((intervals_h30_b20_90 ++ (intervals_h30_b20_91 ++ intervals_h30_b20_92)) ++ (intervals_h30_b20_93 ++ (intervals_h30_b20_94 ++ intervals_h30_b20_95))))))) ++ ((((((intervals_h30_b20_96 ++ (intervals_h30_b20_97 ++ intervals_h30_b20_98)) ++ (intervals_h30_b20_99 ++ (intervals_h30_b20_100 ++ intervals_h30_b20_101))) ++ ((intervals_h30_b20_102 ++ (intervals_h30_b20_103 ++ intervals_h30_b20_104)) ++ (intervals_h30_b20_105 ++ (intervals_h30_b20_106 ++ intervals_h30_b20_107)))) ++ (((intervals_h30_b20_108 ++ (intervals_h30_b20_109 ++ intervals_h30_b20_110)) ++ (intervals_h30_b20_111 ++ (intervals_h30_b20_112 ++ intervals_h30_b20_113))) ++ ((intervals_h30_b20_114 ++ (intervals_h30_b20_115 ++ intervals_h30_b20_116)) ++ (intervals_h30_b20_117 ++ (intervals_h30_b20_118 ++ intervals_h30_b20_119))))) ++ ((((intervals_h30_b20_120 ++ (intervals_h30_b20_121 ++ intervals_h30_b20_122)) ++ (intervals_h30_b20_123 ++ (intervals_h30_b20_124 ++ intervals_h30_b20_125))) ++ ((intervals_h30_b20_126 ++ (intervals_h30_b20_127 ++ intervals_h30_b20_128)) ++ (intervals_h30_b20_129 ++ (intervals_h30_b20_130 ++ intervals_h30_b20_131)))) ++ (((intervals_h30_b20_132 ++ (intervals_h30_b20_133 ++ intervals_h30_b20_134)) ++ (intervals_h30_b20_135 ++ (intervals_h30_b20_136 ++ intervals_h30_b20_137))) ++ ((intervals_h30_b20_138 ++ (intervals_h30_b20_139 ++ intervals_h30_b20_140)) ++ (intervals_h30_b20_141 ++ (intervals_h30_b20_142 ++ intervals_h30_b20_143)))))) ++ (((((intervals_h30_b20_144 ++ (intervals_h30_b20_145 ++ intervals_h30_b20_146)) ++ (intervals_h30_b20_147 ++ (intervals_h30_b20_148 ++ intervals_h30_b20_149))) ++ ((intervals_h30_b20_150 ++ (intervals_h30_b20_151 ++ intervals_h30_b20_152)) ++ (intervals_h30_b20_153 ++ (intervals_h30_b20_154 ++ intervals_h30_b20_155)))) ++ (((intervals_h30_b20_156 ++ (intervals_h30_b20_157 ++ intervals_h30_b20_158)) ++ (intervals_h30_b20_159 ++ (intervals_h30_b20_160 ++ intervals_h30_b20_161))) ++ ((intervals_h30_b20_162 ++ (intervals_h30_b20_163 ++ intervals_h30_b20_164)) ++ (intervals_h30_b20_165 ++ (intervals_h30_b20_166 ++ intervals_h30_b20_167))))) ++ ((((intervals_h30_b20_168 ++ (intervals_h30_b20_169 ++ intervals_h30_b20_170)) ++ (intervals_h30_b20_171 ++ (intervals_h30_b20_172 ++ intervals_h30_b20_173))) ++ ((intervals_h30_b20_174 ++ (intervals_h30_b20_175 ++ intervals_h30_b20_176)) ++ (intervals_h30_b20_177 ++ (intervals_h30_b20_178 ++ intervals_h30_b20_179)))) ++ (((intervals_h30_b20_180 ++ (intervals_h30_b20_181 ++ intervals_h30_b20_182)) ++ (intervals_h30_b20_183 ++ (intervals_h30_b20_184 ++ intervals_h30_b20_185))) ++ ((intervals_h30_b20_186 ++ (intervals_h30_b20_187 ++ intervals_h30_b20_188)) ++ ((intervals_h30_b20_189 ++ intervals_h30_b20_190) ++ (intervals_h30_b20_191 ++ intervals_h30_b20_192))))))))

def cert_h30_b20 : UnifiedCert where
  qCut := 361721655239398469010226459513012779533283098624
  envExc := envExc_h30_b20
  envDelta := envDelta_h30_b20
  exactN6 := exactN6_h30_b20
  excTabs := excTabs_h30_b20
  nearTabs := nearTabs_h30_b20
  p1Tabs := p1Tabs_h30_b20
  deltaCands := deltaCands_h30_b20
  intervals := intervals_h30_b20

end leanSphincs.Security.Unified
